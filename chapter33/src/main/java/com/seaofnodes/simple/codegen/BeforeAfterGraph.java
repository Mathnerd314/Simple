package com.seaofnodes.simple.codegen;

import com.seaofnodes.graph.GraphSnapshot;
import com.seaofnodes.simple.node.FreeNode;
import com.seaofnodes.simple.node.NewNode;
import com.seaofnodes.simple.node.Node;
import com.seaofnodes.simple.print.SimpleGraphAdapter;
import java.util.*;

/** Before/after Sea-of-Nodes graph output (Graphviz DOT) for the
 *
 *  Theory role: presentation only.  Shows the zero-&gt;freed
 *  transitions the pass inserted, as a graph diff; no analysis
 *  decision is made or changed here.
 *  FreeInsertion driver, so the free insertion can be demoed as a
 *  graph diff, not just a table.
 *
 *  Node kinds, edge roles, labels and types come from Simple's own
 *  visualizer adapter ({@link SimpleGraphAdapter} /
 *  {@link GraphSnapshot}) -- the same classification the browser
 *  viewer in graph/ uses -- and the colors below are the viewer's
 *  (graph/web/render.js): CTRL edges #b63838, MEM #2867b2,
 *  DATA #536477, ASSOC #9396a3; node fills by kind (CTRL/REGION/
 *  START/STOP #fff1c4, LOOP/FUN/UNIT #ffe0ab, MEM #dcecff,
 *  PHI #f5e4fa, SCOPE #e5e0ff, DATA #edf3f7). Two overrides for
 *  the demo: a FreeNode is solid red with a bold
 *  {@code free new#<site>} label, and a NewNode allocation site is
 *  green with a {@code new#<site>} label, so the before graph
 *  (green, no red) and the after graph (red frees) diff at a
 *  glance. Edges are drawn def -&gt; use (flow direction); the
 *  snapshot records them use -&gt; def with the input slot index,
 *  which is kept as the edge label for slots &gt;= 2.
 *
 *  A snapshot is detached (labels/edges copied at capture time),
 *  so capturing "before" and then letting insertion mutate the
 *  graph is safe. Capture is read-only: it must not change any
 *  analysis decision, and the driver verifies identical numbers
 *  with and without the graph flag.
 *
 *  Large graphs: above {@link #FOCUS_THRESHOLD} nodes (TicTacToe
 *  + sys is ~10,900) a full DOT is not demoable, so the writer
 *  emits a FOCUSED subgraph instead: every NewNode site and
 *  FreeNode, plus their immediate def/use neighbours (1 hop).
 *  The DOT header and the driver output say so, with counts.
 *  The small programs are always drawn whole. */
public final class BeforeAfterGraph {

    /** Above this many snapshot nodes, emit the focused subgraph. */
    static final int FOCUS_THRESHOLD = 800;

    /** One detached graph capture, ready to render as DOT. */
    public static final class Capture {
        public final String title;
        final GraphSnapshot snap;
        /** FreeNode id -> allocation site (NewNode) id it frees. */
        final Map<Integer,Integer> freeAlloc;
        /** NewNode allocation site ids present in the snapshot. */
        final Set<Integer> newIds;
        Capture(String title, GraphSnapshot snap,
                Map<Integer,Integer> freeAlloc, Set<Integer> newIds) {
            this.title = title; this.snap = snap;
            this.freeAlloc = freeAlloc; this.newIds = newIds;
        }
        public int totalNodes() { return snap.nodes().size(); }
        public int freeCount() { return freeAlloc.size(); }
        public int newCount() { return newIds.size(); }
        public boolean focused() { return totalNodes() > FOCUS_THRESHOLD; }

        /** Node ids to draw: all of them, or the focused subgraph. */
        Set<Integer> shownIds() {
            Set<Integer> all = new HashSet<>();
            for( GraphSnapshot.Node n : snap.nodes() ) all.add(n.id());
            if( !focused() ) return all;
            // Seeds: allocation sites and frees. Neighbours: their
            // defs (edge targets of a seed) and their uses (nodes
            // with an edge to a seed). One hop only -- enough to
            // see what feeds the allocation/free and what consumes
            // it, without pulling in the whole program.
            Set<Integer> shown = new HashSet<>();
            shown.addAll(newIds);
            shown.addAll(freeAlloc.keySet());
            for( GraphSnapshot.Node n : snap.nodes() ) {
                boolean seed = shown.contains(n.id());
                for( GraphSnapshot.Edge e : n.edges() ) {
                    if( e.def()==0 ) continue;
                    if( seed ) shown.add(e.def());          // def of a seed
                    if( shown.contains(e.def()) && (newIds.contains(e.def())
                            || freeAlloc.containsKey(e.def())))
                        shown.add(n.id());                  // use of a seed
                }
            }
            shown.retainAll(all);
            return shown;
        }

        public int shownNodes() { return shownIds().size(); }

        public int shownEdges() {
            Set<Integer> shown = shownIds();
            int c = 0;
            for( GraphSnapshot.Node n : snap.nodes() ) {
                if( !shown.contains(n.id()) ) continue;
                for( GraphSnapshot.Edge e : n.edges() )
                    if( e.def()!=0 && shown.contains(e.def()) ) c++;
            }
            return c;
        }

        /** Render as Graphviz DOT. */
        public String toDot() {
            Set<Integer> shown = shownIds();
            StringBuilder sb = new StringBuilder();
            sb.append("// ").append(title).append("\n");
            sb.append("// nodes: ").append(shown.size()).append(" shown of ")
              .append(totalNodes()).append(" total");
            if( focused() )
                sb.append(" (FOCUSED subgraph: NewNode sites + FreeNodes + 1-hop neighbours;")
                  .append(" full graph too large to demo)");
            sb.append("\n// edges: ").append(shownEdges())
              .append(", NewNode sites: ").append(newCount())
              .append(", FreeNodes: ").append(freeCount()).append("\n");
            sb.append("digraph cpa {\n");
            sb.append("  rankdir=TB;\n  nodesep=0.35;\n  ranksep=0.55;\n");
            sb.append("  labelloc=\"t\";\n  fontsize=13;\n");
            sb.append("  label=\"").append(esc(title))
              .append("\\nred = free (compiler-inserted), green = new (allocation site)")
              .append("\\nCTRL edge red solid, MEM blue dashed, DATA gray dotted\";\n");
            sb.append("  node [shape=box, style=\"rounded,filled\", fontname=\"Helvetica\", fontsize=10];\n");
            sb.append("  edge [fontname=\"Helvetica\", fontsize=8];\n");
            for( GraphSnapshot.Node n : snap.nodes() ) {
                if( !shown.contains(n.id()) ) continue;
                sb.append("  n").append(n.id()).append(" [label=\"")
                  .append(esc(nodeLabel(n))).append("\", fillcolor=\"")
                  .append(fill(n)).append("\", color=\"").append(border(n)).append("\"");
                if( freeAlloc.containsKey(n.id()) )
                    sb.append(", fontcolor=\"white\", fontname=\"Helvetica-Bold\", penwidth=2.5");
                else if( newIds.contains(n.id()) )
                    sb.append(", fontname=\"Helvetica-Bold\", penwidth=2");
                sb.append("];\n");
            }
            for( GraphSnapshot.Node n : snap.nodes() ) {
                if( !shown.contains(n.id()) ) continue;
                for( GraphSnapshot.Edge e : n.edges() ) {
                    if( e.def()==0 || !shown.contains(e.def()) ) continue;
                    sb.append("  n").append(e.def()).append(" -> n").append(n.id())
                      .append(" [color=\"").append(edgeColor(e.role())).append("\"");
                    String style = edgeStyle(e.role());
                    if( style!=null ) sb.append(", style=").append(style);
                    if( e.role()==GraphSnapshot.Role.CTRL ) sb.append(", penwidth=1.6");
                    String lab = e.label()!=null ? e.label()
                               : e.idx()>=2 ? String.valueOf(e.idx()) : null;
                    if( lab!=null ) sb.append(", label=\"").append(esc(lab)).append("\"");
                    sb.append("];\n");
                }
            }
            sb.append("}\n");
            return sb.toString();
        }

        private String nodeLabel(GraphSnapshot.Node n) {
            Integer alloc = freeAlloc.get(n.id());
            if( alloc!=null ) return "free new#" + alloc + "\n#" + n.id();
            String lab = trunc(n.label(), 40);
            if( newIds.contains(n.id()) ) return "new#" + n.id() + "\n" + lab;
            String s = lab + " #" + n.id();
            // Type line only when it is short enough to read; ctrl
            // tuple types are pages long and just clutter the demo.
            if( n.type()!=null && !n.type().isEmpty() && n.type().length()<=40 )
                s += "\n" + n.type().replace("\n", " ");
            return s;
        }

        private String fill(GraphSnapshot.Node n) {
            if( freeAlloc.containsKey(n.id()) ) return "#e5484d";
            if( newIds.contains(n.id()) ) return "#b7e1b0";
            return switch( n.kind() ) {
                case CTRL, REGION, START, STOP -> "#fff1c4";
                case LOOP, FUN, UNIT -> "#ffe0ab";
                case MEM -> "#dcecff";
                case PHI -> "#f5e4fa";
                case SCOPE -> "#e5e0ff";
                case DATA -> "#edf3f7";
            };
        }

        private String border(GraphSnapshot.Node n) {
            if( freeAlloc.containsKey(n.id()) ) return "#8f1d22";
            if( newIds.contains(n.id()) ) return "#2e7d32";
            return "#536477";
        }

        private static String edgeColor(GraphSnapshot.Role r) {
            return switch( r ) {
                case CTRL -> "#b63838";
                case MEM -> "#2867b2";
                case DATA -> "#536477";
                case ASSOC -> "#9396a3";
            };
        }

        private static String edgeStyle(GraphSnapshot.Role r) {
            return switch( r ) {
                case CTRL -> null;              // solid
                case MEM -> "dashed";
                case DATA, ASSOC -> "dotted";
            };
        }

        private static String trunc(String s, int max) {
            if( s==null ) return "?";
            s = s.replace("\n", " ");
            return s.length()<=max ? s : s.substring(0, max-1) + "…";
        }

        private static String esc(String s) {
            return s.replace("\\", "\\\\").replace("\"", "\\\"")
                    .replace("\n", "\\n");
        }
    }

    /** Capture the current graph. Read-only; safe to call before
     *  and after insertion on the same CodeGen. */
    public static Capture capture(CodeGen code, String title) {
        GraphSnapshot snap = new SimpleGraphAdapter().snap("cpa", 0, code._start);
        Set<Integer> snapIds = new HashSet<>();
        for( GraphSnapshot.Node n : snap.nodes() ) snapIds.add(n.id());
        Map<Integer,Integer> freeAlloc = new HashMap<>();
        Set<Integer> newIds = new HashSet<>();
        code._start.walk(n -> {
            if( n instanceof FreeNode f && snapIds.contains(f._nid) )
                freeAlloc.put(f._nid, f._alloc._nid);
            if( n instanceof NewNode && snapIds.contains(n._nid) )
                newIds.add(n._nid);
            return null;
        });
        return new Capture(title, snap, freeAlloc, newIds);
    }
}
