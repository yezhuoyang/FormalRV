# Design I: reuse of a gadget summary by translation must not move a site no formal places

Status: soundness fix, scratch prototype, for the owner's decision. Nothing is installed.
Labels: **REPO** = the tree file `ftq_vm/ocaml/resource_vm.ml` (sha1 0c7b5817…, line numbers of that
file). **PROPOSAL** = this fix. **MEASURED** = run in this folder on 2026-10-06 (`out/RESULTS_I.txt`).

## 1. Summary

- The tree VM admits listings it must refuse, through the reuse of a flat gadget's summary at other
  arguments ("translation"). Two forms are demonstrated; the first is the reviewer's.
- Fix I refuses the reuse where the translation cannot be shown exact. It never changes what a
  walk computes: a gadget not reused is walked, as with `FORMALRV_VM_NO_REUSE=1`.
- GE2021: no gadget of the installed listing has the shape of the first form. On the seven one-call
  extracts the fixed VM, the tree VM and the fixed VM without reuse agree in every figure. The full
  listing was not run without reuse (3x to 9x the CPU on the extracts).
- The build to gate is `vm_I3.exe`.

## 2. Mechanism (REPO)

1. **What qualifies** (`offset_shape`, 2623; comment 2610–2616): a gadget with no loop, guard or
   call, a span free of formals, and every formal used only as an operand offset `reg[f + c]`.
   For each (formal, register) it records the hull `[lo, hi)` of the offsets: the formal's *region*.
   An operand with no formal in it is read and ignored (2652, 2657: `None -> ()`).
2. **The template store** (4528–4529): the first walked call of such a gadget stores its measured
   summary with that call's arguments and bounds. One template per gadget name, never replaced.
3. **How sites are stored**: a summary's port lists are merged by `merge_sites` (1366): sites with the
   same symbolic terms that overlap or abut become one site. Nothing records which operand a port
   site came from.
4. **Translation** (`translate_template`, 3247). For another call:
   - the *current* regions must respect register bounds and be apart for different formals (3256–3262);
   - each port site of the template is given to the formals whose region, at the template's
     arguments, **contains** it (`owners`, 3264–3265); with exactly one owner it is moved by that
     formal's change (`move`, 3266–3269); with none or several the reuse is abandoned;
   - a site of a register in which no formal has a region is left where it is (3266);
   - the template's obligations are dropped and replaced by the regions' register bounds (3272).
5. **What decides reuse**: only the tests in 4. A cached summary for the *same* arguments is a
   separate, exact-key cache (4481) and is not affected.

## 3. The class

A port site is moved correctly only if every qubit or cell in it was placed by the formal that
owns it. Translation infers that from containment at the first call. It is wrong when:

| Form | Coincidence at the first call | What goes wrong at a later call | Shown |
|---|---|---|---|
| A. fixed against formal-placed | an operand no formal places (a literal address, a global, a parity family's binder) lies inside a formal's region, or is merged with one of its sites | the fixed site is moved with the formal (a conflict on it is missed), or counted once for two (footprint too small) | reviewer's `t/reuse_bug`, MEASURED |
| B. two formals | one formal's site lies inside another's region (a hull with a gap) next to one of its sites, and the two merge | the merged site is moved by one formal only | `hand/two_formals_private_overlap_then_apart.sysprog`: tree validates, without reuse `SSA_REALLOCATION`. MEASURED |
| C. `source` record cell placed by a formal | none needed: the port site's register is "source c" (1321), no region names it, so it is never moved | the cell stays at the first call's address | from the code; the generator did not produce a differing verdict |
| D. obligations | the template was walked with a parameter in an argument and assumed a disjointness or table extent | the assumption is dropped at reuse (3272) | from the code; not reached once A and B are closed, kept out explicitly |

- **Components affected**: every translated list: borrowed, returned, consumed and private sites,
  use windows, record reads, writes and decodes, classical-memory imports and exports. Not affected:
  times, busy windows, services, peaks, counts (they do not depend on the placement of such a gadget).
- **Order matters** because the template is the first call only: with the coincidence at the first
  call the later calls are wrong; with it at a later call that call finds no single owner and is
  walked (the reviewer's "other order" listings).
- **Two formals with a use window each** are already refused: the window of the inner site has two
  owners. Form B needs sites that appear only in merged lists (private cells).
- **A formal-placed site merged with a site based on the caller's loop index**: not possible inside
  the gadget (its operands see only its formals and globals); the caller's index enters through the
  arguments and is handled by the algebra of `delta` (3252).
- **Per-loop interning of deferred obligations** (`borrow_ids`, 355): not involved; translation
  creates no such obligation.

## 4. The fix (PROPOSAL; `tools/patch_i.py`, `patches/I.patch`)

1. **A gadget is never reused by translation** when a register that holds a formal's region also
   holds an operand no formal places, or when a formal places a `source` cell (forms A and C). This
   is decided from the gadget's text by the scan that already reads every operand (`reuse_unsafe`).
   The scan's answer for other uses (the maintenance round-body test, 4931) is unchanged.
2. **A template whose regions of different formals are not apart at its own placement is not
   reused** (form B). The test is the one already made for the current placement.
3. **A template that carries an obligation other than a register bound or a parameter-domain
   obligation (`P:`) is not reused** (form D). `P:` speaks of the first call's arguments, not of
   sites, and the translation is plain algebra in the arguments. (A first prototype refused `P:` too;
   that cost the reuse of `surfaceRound` in GE2021 and of three corpus programs for no reason.)

Not reused means walked at that placement: the result is the one `FORMALRV_VM_NO_REUSE=1` gives.

## 5. Soundness argument

Take a gadget that is still reused, a template T made at arguments a0, and a call at arguments a.

- By 1, in every register with a region each operand is `f + c` for a formal f, so each site the
  walk at a0 produced there is `a0(f) + c`, inside f's region at a0.
- By 2, regions of different formals at a0 share no address. A merged port site lies in one region
  (it is contained in one, or the reuse is abandoned), so it holds sites of that one formal only.
- Moving it by `a(f) - a0(f)` gives exactly the sites `a(f) + c`: what the walk at a produces.
  Merging commutes with a common shift.
- Registers without a region hold only operands without formals: the same sites at every call.
- Times, services, peaks and counts of such a body do not depend on the arguments (REPO 2613).
- The checks a walk makes that do depend on the placement are remade: register bounds (3254–3259),
  different formals apart (3260–3262). Same-formal operand pairs keep their distance. By 3 nothing
  else was assumed.

So a reused summary equals the walked one. The differential test checks this statement directly.

## 6. What is no longer reused, and the cost

MEASURED (`out/RESULTS_I.txt`): corpus 591/591 identical in four configurations, work counters included;
GE2021 extracts with the same node counts as the tree VM; suite 1,294 passed. No reuse is lost in any of them.

- Gadgets of form A or C: walked at every placement. Before, they were reused only when the fixed
  site happened to lie inside a formal's region at the first call, that is, only in the wrong case;
  in every other case the reuse was already abandoned (no owner).
- Templates of form B: gadgets whose formals' regions overlap at the first call.

## 7. Independence from H

I touches `offset_shape` and `translate_template`; H touches `absorb`, the `every` region and adds
`memory_staircase`. The two patches share no hunk. MEASURED: applied to the tree file in either order
they give the same file, and it builds.
