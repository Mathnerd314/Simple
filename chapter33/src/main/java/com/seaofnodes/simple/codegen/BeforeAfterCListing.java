package com.seaofnodes.simple.codegen;

import com.seaofnodes.simple.node.*;
import com.seaofnodes.simple.print.IRPrinter;
import com.seaofnodes.simple.type.*;
import com.seaofnodes.simple.util.SB;
import java.util.*;

/** C-style listing output for the FreeInsertion driver (`c` flag):
 *
 *  Theory role: presentation only, in scheduled order.  The
 *  listing is where a free landing before its last use is visible
 *  to a human reader; it caught the scheduling bug the graph
 *  checker could not see.
 *  the Sea-of-Nodes graph rendered as readable pseudo-C, so where
 *  the inserted {@code free()} calls land is obvious at a glance.
 *  The DOT graphs (BeforeAfterGraph) proved hard to read for this; a
 *  listing is linear, like the source.
 *
 *  <h2>Shape</h2>
 *  One C function per FunNode, blocks in node-id order (roughly
 *  source order) with {@code L<nid>} labels -- the label is the
 *  block head's node id, so a line cross-references the DOT graph
 *  and the driver's frontier edges ({@code 252->273} is
 *  {@code L252} falling through to {@code L273}). Terminators are
 *  honest goto: {@code if (cond) goto Lx; else goto Ly;}, plain
 *  {@code goto} (omitted on fallthrough to the next printed
 *  block), {@code return expr;}. No fake structured if/while is
 *  reconstructed -- a loop head is labelled as one, with its
 *  backedge predecessor named.
 *
 *  Block and statement order is the SCHEDULER's, not ours: the
 *  driver drives a disposable graph to LocalSched and this
 *  renderer prints blocks in {@code code._cfg} order
 *  (GlobalCodeMotion reverse post-order) with statements in each
 *  block head's {@code _outputs} order (the ListScheduler's
 *  within-block schedule) -- the ground truth for where a
 *  FreeNode lands. Only if scheduling fails does it fall back to
 *  node-id block order and dependency-ordered statements (the
 *  GuardedUsesRemaining-style approximation), and the listing header says so.
 *  Statements are the block's mem/data-effecting nodes (New, Free,
 *  Call, Load, Store). Pure expressions (arithmetic, comparisons,
 *  casts) are inlined. Values that need a name get one: parameters
 *  and Phis keep their source label ({@code arg}, {@code b},
 *  {@code r}; duplicates get a {@code _<nid>} suffix), allocation
 *  pointers are {@code <type><nid>} ({@code box336}), everything
 *  else is {@code t<nid>}.
 *
 *  <ul>
 *  <li>Allocation: {@code Box *box336 = new Box;  // new#336}.
 *      Constructor field stores follow as ordinary stores (the
 *      constructor is inlined in this IR).</li>
 *  <li>Inserted free, unmissable, on its own line:
 *      {@code free(b);  // <== INSERTED free new#336}.</li>
 *  <li>Phi nodes at a join are comments, not assignments (there
 *      is no single execution point where a Phi "happens"):
 *      {@code // b = phi(NULL, box336);  // Phi#183, from L117/L120}.
 *      Memory Phis/joins are omitted entirely.</li>
 *  <li>The non-null refinement cast {@code (!=0)} (GuardNode),
 *      ConstructNode and ReadOnlyNode print as nothing -- they
 *      are type refinements, not computations. The guarded load
 *      still shows under its branch, which is the point.</li>
 *  <li>Class/static fields print as {@code Test.b}; instance
 *      fields as {@code box336->n}; array elements as
 *      {@code ary[i]} only when the offset is a plain index
 *      expression, else {@code ary[byteoff <expr>]}.</li>
 *  </ul>
 *
 *  <h2>Large programs</h2>
 *  Above {@link #PARTIAL_THRESHOLD} nodes (TicTacToe + sys) a full
 *  listing is thousands of lines, so only functions containing a
 *  NewNode site or an inserted FreeNode are printed, labelled
 *  PARTIAL with counts -- the same bounded-honesty rule as the
 *  graph flag's focused subgraph. Small programs are complete.
 *
 *  <p>Scheduling mutates the graph, so the driver never schedules
 *  a graph the analysis or Eval2 still needs: the before listing
 *  schedules a fresh CodeGen, the after listing schedules the
 *  transformed graph only after totality and Eval2. Node text
 *  that is not dressed into C (unrecognized statement kinds) is
 *  Cliff's own IRPrinter line, verbatim, as a comment -- his
 *  format is reused where it fits, not reinvented. ExprPrinter
 *  was checked and not used for expressions: it delegates to
 *  each node's {@code _print1} IR fragment (repeats by name, no
 *  C field syntax).</p> */
public final class BeforeAfterCListing {

    /** Above this many nodes, print only alloc/free functions. */
    static final int PARTIAL_THRESHOLD = 800;

    /** One rendered listing plus its accounting. */
    public static final class Capture {
        public final String title;
        public final String text;
        public final int totalNodes, functionsShown, functionsTotal;
        public final int newCount, freeCount, lines;
        public final boolean partial;
        Capture(String title, String text, int totalNodes,
                int functionsShown, int functionsTotal,
                int newCount, int freeCount, boolean partial) {
            this.title = title; this.text = text;
            this.totalNodes = totalNodes;
            this.functionsShown = functionsShown;
            this.functionsTotal = functionsTotal;
            this.newCount = newCount; this.freeCount = freeCount;
            this.partial = partial;
            this.lines = (int) text.lines().count();
        }
    }

    /** Render unscheduled (fallback order), with the reason in
     *  the header. Read-only. */
    public static Capture capture(CodeGen code, String title, String orderNote) {
        return new Renderer(code, title, false, orderNote).render();
    }

    /** Render a graph already driven to LocalSched: blocks in
     *  code._cfg (GlobalCodeMotion RPO) order, statements in each
     *  head's _outputs (ListScheduler) order. Read-only. */
    public static Capture captureScheduled(CodeGen code, String title) {
        return new Renderer(code, title, true,
            "order: GlobalCodeMotion RPO blocks, ListScheduler within-block").render();
    }

    // ----------------------------------------------------------------

    private static final class Renderer {
        private final CodeGen _code;
        private final String _title;
        private final boolean _scheduled;
        private final String _orderNote;
        /** Block head -> index in code._cfg (scheduled mode). */
        private final Map<CFGNode,Integer> _cfgIndex = new IdentityHashMap<>();
        private final List<Node> _all = new ArrayList<>();
        private final Map<CFGNode,List<CFGNode>> _succ = new IdentityHashMap<>();
        /** CFG node -> enclosing function (BFS from each FunNode). */
        private final Map<CFGNode,FunNode> _funOf = new IdentityHashMap<>();
        private final List<FunNode> _funs = new ArrayList<>();
        /** Block head -> statements assigned to it. */
        private final Map<CFGNode,List<Node>> _stmts = new IdentityHashMap<>();
        /** Value -> C name (identity: Node.equals is structural). */
        private final Map<Node,String> _names = new IdentityHashMap<>();
        private final Set<String> _usedNames = new HashSet<>();
        private int _newCount, _freeCount;
        /** Empty CallEnd head -> its CProj head (label alias). */
        private final Map<CFGNode,CFGNode> _labelAlias = new IdentityHashMap<>();
        private CFGNode labelOf(CFGNode head) {
            return _labelAlias.getOrDefault(head, head);
        }

        Renderer(CodeGen code, String title, boolean scheduled, String orderNote) {
            _code = code; _title = title;
            _scheduled = scheduled; _orderNote = orderNote;
            if( scheduled )
                for( int i=0; i<code._cfg.size(); i++ )
                    _cfgIndex.put(code._cfg.at(i), i);
        }

        Capture render() {
            _code._start.walk(n -> { _all.add(n); return null; });
            buildSucc();
            assignFunctions();
            assignStatements();
            preassignNames();
            boolean partial = _all.size() > PARTIAL_THRESHOLD;
            List<FunNode> shown = new ArrayList<>();
            for( FunNode f : _funs )
                if( !partial || funHasAllocOrFree(f) ) shown.add(f);
            StringBuilder sb = new StringBuilder();
            sb.append("// ").append(_title).append("\n");
            sb.append("// ").append(_orderNote).append("\n");
            sb.append("// pseudo-C listing of the Sea-of-Nodes graph; labels L<nid> are\n");
            sb.append("// block-head node ids (cross-reference the DOT graph / frontier edges).\n");
            sb.append("// Phi joins are comments; memory phis/joins and (!=0) refinement\n");
            sb.append("// casts are omitted (type facts, not computations).\n");
            if( partial )
                sb.append("// PARTIAL listing: ").append(shown.size()).append(" of ")
                  .append(_funs.size()).append(" functions (only those containing a\n")
                  .append("// NewNode site or inserted free); ")
                  .append(_all.size()).append(" nodes total.\n");
            sb.append("// NewNode sites: ").append(_newCount)
              .append(", FreeNodes: ").append(_freeCount).append("\n\n");
            for( FunNode f : shown ) renderFun(sb, f);
            if( shown.isEmpty() ) sb.append("// (no functions with allocations or frees)\n");
            return new Capture(_title, sb.toString(), _all.size(),
                               shown.size(), _funs.size(),
                               _newCount, _freeCount, partial);
        }

        // ---- graph structure ----------------------------------------

        private void buildSucc() {
            for( Node n : _all )
                if( n instanceof CFGNode c ) _succ.put(c, new ArrayList<>());
            for( Node n : _all ) {
                if( !(n instanceof CFGNode c) ) continue;
                if( c instanceof StopNode || c instanceof StopCUNode ) continue;
                for( int i=0; i<c.nOuts(); i++ ) {
                    Node o = c.out(i);
                    if( !(o instanceof CFGNode s) || !_succ.containsKey(s) ) continue;
                    if( s instanceof XCtrlNode || s == _code._start ) continue;
                    if( s instanceof FunNode ) continue;   // call -> callee entry
                    if( s instanceof StopNode || s instanceof StopCUNode ) continue;
                    if( !_succ.get(c).contains(s) ) _succ.get(c).add(s);
                }
            }
        }

        private void assignFunctions() {
            for( Node n : _all ) if( n instanceof FunNode f ) _funs.add(f);
            // Main (entry FunNode reached from program Start) first,
            // then by name/id -- deterministic, demo order.
            _funs.sort(Comparator
                .comparing((FunNode f) -> !(f.in(1)==_code._start
                    || (f._name!=null && f._name.contains("<clinit>"))))
                .thenComparingInt(f -> f._nid));
            for( FunNode f : _funs ) {
                Deque<CFGNode> work = new ArrayDeque<>(List.of(f));
                while( !work.isEmpty() ) {
                    CFGNode c = work.pop();
                    if( _funOf.putIfAbsent(c, f)!=null ) continue;
                    if( c instanceof ReturnNode ) continue; // succ is caller's CallEnd
                    work.addAll(_succ.getOrDefault(c, List.of()));
                }
            }
        }

        private CFGNode headOf(CFGNode c) {
            Set<CFGNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
            while( c!=null && !c.blockHead() ) {
                if( !seen.add(c) ) break;
                Node p = c.nIns()>0 ? c.in(0) : null;
                if( !(p instanceof CFGNode pc) || pc==c ) break;
                c = pc;
            }
            return c;
        }

        /** Block head a statement executes in: its control input's
         *  head, else (loads pinned only by a guard/mem) the first
         *  CFG node reachable through its inputs. Bounded BFS,
         *  mirroring FreeInsertion.cfgOf. */
        private CFGNode blockOf(Node n) {
            if( n instanceof PhiNode phi )
                return phi.in(0) instanceof CFGNode c ? headOf(c) : null;
            // A load pinned only by its guard: follow the pointer
            // input (in(2)) through the guard to its branch first --
            // a plain input BFS finds the offset constant's Start
            // edge and assigns the load to the Start block.
            if( n instanceof MemOpNode m && m.ptr()!=null ) {
                Node x = m.ptr();
                Set<Node> seenPtr = Collections.newSetFromMap(new IdentityHashMap<>());
                while( x!=null && seenPtr.add(x) ) {
                    if( x.nIns()>0 && x.in(0) instanceof CFGNode c
                            && !(c instanceof StartNode) ) return headOf(c);
                    x = (x instanceof GuardNode || x instanceof ConstructNode
                         || x instanceof ReadOnlyNode) ? x.in(1) : null;
                }
            }
            Set<Node> seen = Collections.newSetFromMap(new IdentityHashMap<>());
            Deque<Node> work = new ArrayDeque<>(List.of(n));
            int budget = 4000;
            while( !work.isEmpty() && budget-- > 0 ) {
                Node x = work.poll();
                if( x==null || x instanceof ConstantNode || !seen.add(x) ) continue;
                if( x!=n && x instanceof CFGNode c
                        && !(c instanceof StartNode) ) return headOf(c);
                if( x.nIns()>0 && x.in(0) instanceof CFGNode c
                        && !(c instanceof StartNode) ) return headOf(c);
                for( int i=0; i<x.nIns(); i++ )
                    if( x.in(i)!=null ) work.add(x.in(i));
            }
            return null;
        }

        private static boolean isStmt(Node n) {
            return n instanceof NewNode || n instanceof FreeNode
                || n instanceof CallNode || n instanceof LoadNode
                || n instanceof StoreNode || n instanceof PhiNode
                || n instanceof IfNode || n instanceof ReturnNode;
        }

        private void assignStatements() {
            Set<Node> assigned = Collections.newSetFromMap(new IdentityHashMap<>());
            if( _scheduled ) {
                // Ground truth: a scheduled node's block is its
                // ctrl slot, and the head's _outputs are in
                // ListScheduler order.
                for( CFGNode head : _cfgIndex.keySet() ) {
                    if( !head.blockHead() ) continue;
                    for( int i=0; i<head.nOuts(); i++ ) {
                        Node n = head.out(i);
                        if( n==null || !isStmt(n) || n instanceof MemPhiNode ) continue;
                        _stmts.computeIfAbsent(head, k -> new ArrayList<>()).add(n);
                        assigned.add(n);
                    }
                }
            }
            for( Node n : _all ) {
                if( n instanceof NewNode ) _newCount++;
                if( n instanceof FreeNode ) _freeCount++;
                if( !isStmt(n) || assigned.contains(n) ) continue;
                if( n instanceof MemPhiNode ) continue;
                CFGNode head = blockOf(n);
                if( head==null ) continue;
                _stmts.computeIfAbsent(head, k -> new ArrayList<>()).add(n);
            }
        }

        private boolean funHasAllocOrFree(FunNode f) {
            for( var e : _stmts.entrySet() ) {
                if( _funOf.get(e.getKey())!=f ) continue;
                for( Node s : e.getValue() )
                    if( s instanceof NewNode || s instanceof FreeNode ) return true;
            }
            return false;
        }

        /** Blocks of a function in node-id order, FunNode first. */
        private List<CFGNode> blocksOf(FunNode f) {
            List<CFGNode> blocks = new ArrayList<>();
            for( CFGNode c : _succ.keySet() )
                if( c.blockHead() && _funOf.get(c)==f ) blocks.add(c);
            if( _scheduled )
                blocks.sort(Comparator.comparingInt(
                    c -> _cfgIndex.getOrDefault(c, Integer.MAX_VALUE)));
            else
                blocks.sort(Comparator.comparing((CFGNode c) -> c!=f)
                                      .thenComparingInt(c -> c._nid));
            return blocks;
        }

        /** Successor block heads of a block (through its tail
         *  CFG nodes: If arms, CallEnd, fallthrough Region...). */
        private List<CFGNode> succBlocks(CFGNode head, FunNode f) {
            List<CFGNode> out = new ArrayList<>();
            Set<CFGNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
            Deque<CFGNode> work = new ArrayDeque<>(List.of(head));
            while( !work.isEmpty() ) {
                CFGNode c = work.pop();
                if( !seen.add(c) ) continue;
                for( CFGNode s : _succ.getOrDefault(c, List.of()) ) {
                    if( _funOf.get(s)!=f ) continue;
                    if( s.blockHead() ) { if( !out.contains(s) ) out.add(s); }
                    else work.add(s);
                }
            }
            out.remove(head);
            // A loop backedge to the head itself is a real successor;
            // keep it when the head is a LoopNode.
            if( head instanceof LoopNode )
                for( CFGNode c : seen )
                    if( _succ.getOrDefault(c, List.of()).contains(head)
                            && !out.contains(head) ) out.add(head);
            return out;
        }

        // ---- names ---------------------------------------------------

        private void preassignNames() {
            List<Node> named = new ArrayList<>();
            for( Node n : _all ) {
                if( n instanceof ParmNode p && isDataParm(p) ) named.add(n);
                else if( n instanceof PhiNode && !(n instanceof MemPhiNode)
                         && !(n instanceof ParmNode) ) named.add(n);
                else if( n instanceof ProjNode pr && pr._idx==0
                         && pr.in(0) instanceof NewNode ) named.add(n);
            }
            named.sort(Comparator.comparingInt(n -> n._nid));
            for( Node n : named ) nameOf(n);
        }

        private static boolean isDataParm(ParmNode p) {
            return p._label!=null && !p._label.startsWith("$");
        }

        private String claim(String base, Node n) {
            String name = base;
            if( _usedNames.contains(name) ) name = base + "_" + n._nid;
            _usedNames.add(name);
            _names.put(n, name);
            return name;
        }

        private String nameOf(Node n) {
            String have = _names.get(n);
            if( have!=null ) return have;
            if( n instanceof ParmNode p && isDataParm(p) )
                return claim(sanitize(p._label), n);
            if( n instanceof PhiNode phi && !(n instanceof MemPhiNode) ) {
                String lab = phi._label;
                if( lab!=null && !lab.isEmpty() && !lab.startsWith("$") )
                    return claim(sanitize(lab), n);
                return claim("t" + n._nid, n);
            }
            if( n instanceof ProjNode pr && pr.in(0) instanceof NewNode nn )
                return claim(shortType(nn._ts).toLowerCase(Locale.ROOT) + nn._nid, n);
            return claim("t" + n._nid, n);
        }

        private static String sanitize(String s) {
            String r = s.replaceAll("[^A-Za-z0-9_]", "_");
            if( r.isEmpty() || Character.isDigit(r.charAt(0)) ) r = "_" + r;
            return r;
        }

        /** Test.Box -> Box; class:Test -> Test; ary type -> elem. */
        private static String shortType(TypeStruct ts) {
            if( ts==null || ts._name==null ) return "obj";
            String name = ts._name;
            if( ts.isAry() && ts._fields!=null && ts._fields.length>1 )
                return sanitize(ts._fields[1]._t.str()) + "Ary";
            int dot = name.lastIndexOf('.');
            if( dot>=0 ) name = name.substring(dot+1);
            name = name.replace("class:", "");
            return sanitize(name);
        }

        // ---- expressions ---------------------------------------------

        private String expr(Node n) { return expr(n, 0); }

        private String expr(Node n, int depth) {
            if( n==null ) return "NULL";
            if( depth > 24 ) return "t" + n._nid + "/*...*/";
            // Transparent type refinements: print the value.
            if( n instanceof GuardNode || n instanceof ConstructNode
                    || n instanceof ReadOnlyNode )
                return expr(n.in(n instanceof GuardNode ? 1 : 1), depth+1);
            if( n instanceof ConstantNode ) return constExpr(n);
            if( n instanceof ParmNode || n instanceof PhiNode ) return nameOf(n);
            if( n instanceof ProjNode pr ) {
                if( pr.in(0) instanceof NewNode ) return nameOf(n);
                if( pr.in(0) instanceof CallEndNode ) return nameOf(n);
                return "t" + n._nid;
            }
            if( n instanceof LoadNode ld ) return nameOf(ld);
            if( n instanceof BoolNode b )
                return "(" + expr(b.in(1), depth+1) + " " + b.op() + " "
                     + expr(b.in(2), depth+1) + ")";
            String arith = arithOp(n);
            if( arith!=null )
                return "(" + expr(n.in(1), depth+1) + " " + arith + " "
                     + expr(n.in(2), depth+1) + ")";
            if( n instanceof MinusNode ) return "(-" + expr(n.in(1), depth+1) + ")";
            if( n instanceof NotNode ) return "(!" + expr(n.in(1), depth+1) + ")";
            if( n instanceof ConvertNode || n instanceof ToFloatNode
                    || n instanceof ToIntegerNode || n instanceof PtrToIntNode )
                return "(" + sanitize(n.label()) + ")" + expr(n.in(1), depth+1);
            if( n instanceof CallNode call ) return callExpr(call, depth);
            if( n instanceof ExternNode ex ) return sanitize(ex._extern);
            if( n instanceof FRefNode ) return sanitize(n.label());
            if( n instanceof MemPhiNode || n instanceof MemJoinNode ) return "/*mem*/";
            // Fallback: label applied to data inputs -- honest, if ugly.
            StringBuilder sb = new StringBuilder(sanitize(n.label()))
                .append("#").append(n._nid).append("(");
            boolean first = true;
            for( int i=1; i<n.nIns(); i++ ) {
                if( n.in(i)==null || n.in(i) instanceof CFGNode ) continue;
                if( !first ) sb.append(", ");
                sb.append(expr(n.in(i), depth+1));
                first = false;
            }
            return sb.append(")").toString();
        }

        private static String arithOp(Node n) {
            return switch( n.label() ) {
                case "Add" -> "+";  case "Sub" -> "-";
                case "Mul" -> "*";  case "Div" -> "/";
                case "Mod" -> "%";  case "Shl" -> "<<";
                case "Sar" -> ">>"; case "Shr" -> ">>>";
                case "And" -> "&";  case "Or"  -> "|";
                case "Xor" -> "^";
                default -> null;
            };
        }

        private String constExpr(Node n) {
            Type t = n._type;
            if( t instanceof TypeInteger ti && ti.isConstant() )
                return String.valueOf(ti.value());
            String s = t==null ? "?" : t.str();
            if( s.equals("null") || s.equals("Null") ) return "NULL";
            if( s.contains("class:") ) {
                // Class-object constant: the receiver of static fields.
                String name = s.substring(s.indexOf("class:")+6)
                               .replaceAll("[^A-Za-z0-9_.].*$", "");
                int dot = name.lastIndexOf('.');
                return sanitize(dot>=0 ? name.substring(dot+1) : name);
            }
            if( s.length()<=24 && s.matches("[A-Za-z0-9_.$*?\\[\\] ]+") )
                return sanitize(s.replace("*", "").replace("?", "").trim());
            return "con#" + n._nid + "/*" + trunc(s, 32) + "*/";
        }

        private String callExpr(CallNode call, int depth) {
            String name = call.name();
            if( name==null ) name = expr(call.fptr(), depth+1);
            else name = sanitize(name);
            StringBuilder sb = new StringBuilder(name).append("(");
            for( int i=2; i<call.nIns()-1; i++ ) {
                if( i>2 ) sb.append(", ");
                sb.append(expr(call.in(i), depth+1));
            }
            return sb.append(")").toString();
        }

        private String fieldAccess(MemOpNode m) {
            String ptr = expr(m.ptr());
            String field = m._name==null ? "?" : m._name;
            if( field.equals("[]") ) {
                Node off = m.off();
                // A plain index expression prints as ary[i]; a byte
                // offset computation is labelled as one.
                if( off!=null && (off instanceof ParmNode || off instanceof PhiNode
                        || off instanceof ConstantNode) )
                    return ptr + "[" + expr(off) + "]";
                return ptr + "[byteoff " + expr(off) + "]";
            }
            if( field.equals("#") ) return ptr + "->length";
            // Class receiver (constant) vs instance pointer.
            if( m.ptr() instanceof ConstantNode )
                return ptr + "." + sanitize(field);
            return ptr + "->" + sanitize(field);
        }

        // ---- rendering -----------------------------------------------

        private void renderFun(StringBuilder sb, FunNode f) {
            List<ParmNode> parms = new ArrayList<>();
            for( Node s : _stmts.getOrDefault(f, List.of()) )
                if( s instanceof ParmNode p && isDataParm(p) ) parms.add(p);
            // Parms are PhiNodes assigned to the Fun block; also catch
            // any the statement pass missed via outputs.
            for( int i=0; i<f.nOuts(); i++ )
                if( f.out(i) instanceof ParmNode p && isDataParm(p)
                        && !parms.contains(p) ) parms.add(p);
            parms.sort(Comparator.comparingInt(p -> p._idx));
            String fname = sanitize(f._name==null ? "fun" + f._nid : f._name);
            sb.append("// function ").append(f._name==null ? "?" : f._name)
              .append("  (Fun#").append(f._nid).append(")\n");
            sb.append(fname).append("(");
            for( int i=0; i<parms.size(); i++ ) {
                if( i>0 ) sb.append(", ");
                sb.append(nameOf(parms.get(i)));
            }
            sb.append(") {\n");
            List<CFGNode> blocks = blocksOf(f);
            // An empty CallEnd block is always followed by its ctrl
            // CProj block ("after call#N"): print only the CProj,
            // and point gotos at it.
            _labelAlias.clear();
            List<CFGNode> printBlocks = new ArrayList<>();
            for( CFGNode head : blocks ) {
                if( head instanceof CallEndNode
                        && _stmts.getOrDefault(head, List.of()).isEmpty() ) {
                    for( CFGNode s : _succ.getOrDefault(head, List.of()) )
                        if( s instanceof CProjNode ) _labelAlias.put(head, s);
                    if( _labelAlias.containsKey(head) ) continue;
                }
                printBlocks.add(head);
            }
            for( int bi=0; bi<printBlocks.size(); bi++ ) {
                CFGNode head = printBlocks.get(bi);
                CFGNode next = bi+1<printBlocks.size() ? printBlocks.get(bi+1) : null;
                renderBlock(sb, f, head, next);
            }
            sb.append("}\n\n");
        }

        private void renderBlock(StringBuilder sb, FunNode f,
                                 CFGNode head, CFGNode next) {
            sb.append("  L").append(head._nid).append(":")
              .append("  // ").append(blockComment(head)).append("\n");
            List<Node> stmts = stmtOrder(head);
            // Phi joins first, as comments.
            for( Node s : stmts )
                if( s instanceof PhiNode phi && !(s instanceof ParmNode) )
                    sb.append("    // ").append(nameOf(phi)).append(" = phi(")
                      .append(phiInputs(phi)).append(");  // Phi#").append(phi._nid)
                      .append("\n");
            IfNode ifNode = null;
            ReturnNode ret = null;
            for( Node s : stmts ) {
                if( s instanceof PhiNode ) continue;
                if( s instanceof IfNode iff ) { ifNode = iff; continue; }
                if( s instanceof ReturnNode r ) { ret = r; continue; }
                String line = stmtLine(s);
                if( line!=null ) sb.append("    ").append(line).append("\n");
                else sb.append("    // IR: ").append(irLine(s)).append("\n");
            }
            // Terminator.
            if( ret!=null ) {
                Node val = ret.nIns()>2 ? ret.in(2) : null;
                sb.append("    return")
                  .append(val==null ? "" : " " + expr(val)).append(";\n");
                return;
            }
            if( ifNode!=null ) {
                CFGNode trueArm = null, falseArm = null;
                for( CFGNode s : _succ.getOrDefault(ifNode, List.of()) ) {
                    if( !(s instanceof CProjNode cp) ) continue;
                    if( "True".equals(cp._label) ) trueArm = cp;
                    else if( "False".equals(cp._label) ) falseArm = cp;
                }
                String cond = expr(ifNode.in(1));
                if( cond.startsWith("(") && cond.endsWith(")") )
                    cond = cond.substring(1, cond.length()-1);
                if( trueArm!=null && falseArm!=null )
                    sb.append("    if (").append(cond).append(") goto L")
                      .append(labelOf(trueArm)._nid).append("; else goto L")
                      .append(labelOf(falseArm)._nid).append(";\n");
                else if( trueArm!=null )
                    sb.append("    if (").append(cond).append(") goto L")
                      .append(labelOf(trueArm)._nid).append(";  // false arm dead\n");
                else if( falseArm!=null )
                    sb.append("    if (!").append(cond).append(") goto L")
                      .append(labelOf(falseArm)._nid).append(";  // true arm dead\n");
                return;
            }
            List<CFGNode> succ = succBlocks(head, f);
            if( succ.size()==1 ) {
                if( labelOf(succ.get(0))!=next )
                    sb.append("    goto L").append(labelOf(succ.get(0))._nid).append(";\n");
                // else fallthrough: no line needed
            } else if( succ.size()>1 ) {
                sb.append("    goto {");
                for( int i=0; i<succ.size(); i++ ) {
                    if( i>0 ) sb.append(", ");
                    sb.append("L").append(labelOf(succ.get(i))._nid);
                }
                sb.append("};  // multi-way (see graph)\n");
            }
            // No successor and no return: dead/end block, say nothing.
        }

        private String blockComment(CFGNode head) {
            if( head instanceof FunNode ) return "entry";
            if( head instanceof LoopNode ) {
                StringBuilder sb = new StringBuilder("Loop#")
                    .append(head._nid).append(" head");
                // Backedge predecessors: inputs after the entry input.
                for( int i=2; i<head.nIns(); i++ )
                    if( head.in(i) instanceof CFGNode c )
                        sb.append(", backedge from L").append(headOf(c)._nid);
                return sb.toString();
            }
            if( head instanceof CProjNode cp ) {
                if( cp.in(0) instanceof IfNode iff )
                    return cp._label + " arm of If#" + iff._nid;
                if( cp.in(0) instanceof CallEndNode ce
                        && ce.in(0) instanceof CallNode call )
                    return "after " + (call instanceof FreeNode ? "free" : "call")
                         + "#" + call._nid;
                return "CProj#" + head._nid;
            }
            if( head instanceof CallEndNode ce && ce.in(0) instanceof CallNode call )
                return "after " + (call instanceof FreeNode ? "free" : "call")
                     + "#" + call._nid;
            if( head instanceof RegionNode ) return "Region#" + head._nid + " join";
            return head.label() + "#" + head._nid;
        }

        private String phiInputs(PhiNode phi) {
            StringBuilder sb = new StringBuilder();
            for( int i=1; i<phi.nIns(); i++ ) {
                if( i>1 ) sb.append(", ");
                sb.append(expr(phi.in(i)));
            }
            return sb.toString();
        }

        /** One statement line, or null to omit. */
        private String stmtLine(Node s) {
            if( s instanceof FreeNode free )
                return "free(" + expr(free.in(2)) + ");"
                     + "  // <== INSERTED free new#" + free._alloc._nid;
            if( s instanceof NewNode nn ) {
                Node ptr = null;
                for( int i=0; i<nn.nOuts(); i++ )
                    if( nn.out(i) instanceof ProjNode pr && pr._idx==0 ) ptr = pr;
                String type = shortType(nn._ts);
                String name = ptr!=null ? nameOf(ptr) : "t" + nn._nid;
                if( nn._ts!=null && nn._ts.isAry() )
                    return type + " *" + name + " = new " + type
                         + "[/*bytes*/ " + expr(nn.in(1)) + "];  // new#" + nn._nid;
                return type + " *" + name + " = new " + type + ";  // new#" + nn._nid;
            }
            if( s instanceof CallNode call ) {
                Node result = null;
                CallEndNode cend = call.cend();
                if( cend!=null )
                    for( int i=0; i<cend.nOuts(); i++ )
                        if( cend.out(i) instanceof ProjNode pr && pr._idx==2 )
                            result = pr;
                String callStr = callExpr(call, 0);
                if( result!=null && result.nOuts()>0 )
                    return nameOf(result) + " = " + callStr + ";  // call#" + call._nid;
                return callStr + ";  // call#" + call._nid;
            }
            if( s instanceof LoadNode ld )
                return nameOf(ld) + " = " + fieldAccess(ld) + ";  // ld#" + ld._nid;
            if( s instanceof StoreNode st )
                return fieldAccess(st) + " = " + expr(st.in(4)) + ";";
            return null;
        }

        /** Statements of a block in dependency order (topological
         *  over intra-block def-use, node-id tiebreak). */
        private List<Node> stmtOrder(CFGNode head) {
            List<Node> stmts = new ArrayList<>(_stmts.getOrDefault(head, List.of()));
            if( _scheduled ) return stmts; // ListScheduler order, as assigned
            Set<Node> inBlock = Collections.newSetFromMap(new IdentityHashMap<>());
            inBlock.addAll(stmts);
            Map<Node,Integer> indeg = new IdentityHashMap<>();
            Map<Node,List<Node>> users = new IdentityHashMap<>();
            for( Node n : stmts ) {
                // A Phi's backedge input is defined in a later block
                // iteration; intra-block Phi inputs must not order
                // the Phi after its own loop body.
                Set<Node> deps = n instanceof PhiNode ? Set.of()
                                                        : stmtDeps(n, inBlock);
                indeg.put(n, deps.size());
                for( Node dep : deps )
                    users.computeIfAbsent(dep, k -> new ArrayList<>()).add(n);
            }
            PriorityQueue<Node> ready =
                new PriorityQueue<>(Comparator.comparingInt(n -> n._nid));
            for( Node n : stmts ) if( indeg.get(n)==0 ) ready.add(n);
            List<Node> order = new ArrayList<>();
            while( !ready.isEmpty() ) {
                Node n = ready.poll();
                order.add(n);
                for( Node u : users.getOrDefault(n, List.of()) ) {
                    int d = indeg.get(u)-1;
                    indeg.put(u, d);
                    if( d==0 ) ready.add(u);
                }
            }
            if( order.size() < stmts.size() ) {
                Set<Node> placed = Collections.newSetFromMap(new IdentityHashMap<>());
                placed.addAll(order);
                List<Node> rest = new ArrayList<>();
                for( Node n : stmts ) if( !placed.contains(n) ) rest.add(n);
                rest.sort(Comparator.comparingInt(n -> n._nid));
                order.addAll(rest);
            }
            return order;
        }

        /** Intra-block statement dependencies of n, expanding
         *  through non-statement nodes (Proj, Construct, Guard,
         *  arithmetic): a constructor store's pointer input is a
         *  Construct of the NewNode's Proj, so the direct-input
         *  graph alone would order the store before the new. */
        private Set<Node> stmtDeps(Node n, Set<Node> inBlock) {
            Set<Node> deps = Collections.newSetFromMap(new IdentityHashMap<>());
            Set<Node> seen = Collections.newSetFromMap(new IdentityHashMap<>());
            Deque<Node> work = new ArrayDeque<>();
            for( int i=0; i<n.nIns(); i++ )
                if( n.in(i)!=null ) work.add(n.in(i));
            int budget = 2000;
            while( !work.isEmpty() && budget-- > 0 ) {
                Node x = work.poll();
                if( x==null || x==n || !seen.add(x) ) continue;
                if( inBlock.contains(x) ) { deps.add(x); continue; }
                if( x instanceof PhiNode || x instanceof ParmNode
                        || x instanceof ConstantNode || x instanceof CFGNode )
                    continue;
                for( int i=0; i<x.nIns(); i++ )
                    if( x.in(i)!=null ) work.add(x.in(i));
            }
            return deps;
        }

        /** Cliff's IRPrinter line for a node, whitespace-collapsed,
         *  for statement kinds not dressed into C. */
        private static String irLine(Node n) {
            try {
                SB sb = new SB();
                IRPrinter.printLine(n, sb);
                return trunc(sb.toString().trim().replaceAll("\\s+", " "), 110);
            } catch( Throwable t ) {
                return n.label() + "#" + n._nid;
            }
        }

        private static String trunc(String s, int max) {
            s = s.replace("\n", " ");
            return s.length()<=max ? s : s.substring(0, max-1) + "…";
        }
    }
}
