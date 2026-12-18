package com.seaofnodes.simple.node;

import com.seaofnodes.simple.codegen.*;
import com.seaofnodes.simple.type.*;

/**
 * FreeNode: a compiler-inserted call to libc {@code free(ptr)}.
 *
 * <p>Mode 1 of the CpaFreeInsert pass (heap + free insertion) creates one
 * FreeNode per heap allocation site at the CPA frontier: the first control
 * point where the object can no longer be used. The node is a CallNode to
 * the {@code free} extern, with inputs [ctrl, mem, ptr(New)] and outputs
 * [ctrl, mem] (via its CallEndNode), so it threads through the control and
 * memory chains exactly like any other call. It lowers to a direct libc
 * {@code free} call: {@code Encoding.externalAddress} resolves the symbol
 * via SENTINEL_FREE, and the native codegen emits the call through the
 * existing extern-call mechanism (the same route as NewNode -&gt; CALLOC
 * and array .del() -&gt; simple_array_delete). The extern function
 * pointer is built the same way array .del() builds its own
 * (References.java): a fresh fidx mapped to the symbol "free" and a
 * one-argument (ptr) -&gt; void TypeFunPtr.
 *
 * <p>Unlike a user call, {@code free} retains nothing: {@link #exposed}
 * returns {@link TypeMem#START}, so escape facts never treat the freed
 * pointer as escaping to the callee.
 *
 * <p>Mode 2 (stack/region refinement) never creates a FreeNode: a site the
 * free analysis already covers is instead recorded as reclaimed by its
 * frame/region exit, and the FreeNode that mode 1 would have placed is
 * simply not inserted.
 */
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
    /** Human-readable residualization note for listings/reports. */
    public String _residualNote;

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
