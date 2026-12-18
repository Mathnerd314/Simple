package com.seaofnodes.simple.node;

import com.seaofnodes.simple.codegen.*;
import com.seaofnodes.simple.type.*;

/** A compiler-inserted call to libc {@code free(ptr)}: inputs
 *  [ctrl, mem, ptr], outputs [ctrl, mem] via its CallEndNode, so it
 *  threads through the control and memory chains like any other call
 *  and lowers through the existing extern-call mechanism (the route
 *  NewNode -> CALLOC takes).  Mode 1 of CpaFreeInsert creates one per
 *  heap site at its frontier, the first point of non-use; mode 2
 *  never creates one (the site is recorded as reclaimed at its
 *  frame/region boundary instead).
 *
 *  Unlike a user call, {@code free} retains nothing: {@link #exposed}
 *  returns {@link TypeMem#START}, so escape facts never treat the
 *  freed pointer as escaping to the callee. */
public class FreeNode extends CallNode {
    /** The allocation this free reclaims. For a residualized
     *  copies-in-container free this is one of the container's
     *  element sites; the runtime object freed is whichever
     *  instance's counter reached zero, which may come from any
     *  of the element sites (see _residualized). */
    public final NewNode _alloc;

    /** Residualized guarded free: inserted by the
     *  copies-in-container residualization (CpaFreeInsert), executed
     *  only under a synthesized {@code copiesInContainer == 0} test
     *  at a container abandonment transition. The guard, not a
     *  static frontier, is what makes this free exact: it fires
     *  once per object, on the transition that destroys the last
     *  copy in the container. */
    public boolean _residualized;
    public String _residualNote; // for listings/reports

    public FreeNode(NewNode alloc, Node ctrl, Node mem, Node ptr) {
        super(null, ctrl, mem, ptr, freeFptr());
        _alloc = alloc;
    }

    /** Extern function pointer for libc {@code free}. The argument type
     *  is TypeMemPtr.BOT (nullable *void: the union of *void and Null),
     *  not NOTBOT: free(NULL) is a no-op in C, and the pointer the pass
     *  frees can be a nullable Phi (e.g. a loop-exit value), so a
     *  non-null-only parameter would fail TypeCheck on it. */
    public static Node freeFptr() {
        int fidx = CodeGen.CODE.fidx("free");
        CodeGen.CODE.externFunc(fidx, "free");
        TypeFunPtr tfp = TypeFunPtr.make(false, new Type[]{TypeMemPtr.BOT}, TypeInteger.BOT).makeFrom(fidx);
        return new ExternNode(tfp, "free").peephole();
    }

    /** {@code free} retains nothing: the freed pointer does not escape. */
    @Override TypeMem exposed(Node dep) {
        dep.addDepForwards(this);
        dep.addDepForwards(fptr());
        return TypeMem.START;
    }
}
