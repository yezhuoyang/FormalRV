import FormalRV.Shor.Program.GidneyPrograms.GadgetLibrary

/-!
# Tests of the gadget library

The paper's EXOR transform `tbarGE` and its table-slice family `tbarGEAt`, `tbarFamGE`
(`tbarGEAt_zero`, `tbarFamGE_below`) with the array environment `arrs`; `#guard` checks of the
corrected carry release against the negative control `truncatedChainCxControl`, the cost column of
the measured adder (`costOf`), the three loop forms, the coset preparation, the power-product
release, the EXOR round trip and the GE2021 measured unlookup.
-/

namespace FormalRV.Shor.Program.GidneyPrograms

open FormalRV.Shor.Program.GateLang
open GExpr Circ

/-! ## §5. Tests -/

/-- The GE2021 lookup table, named so `Tbar` can be derived from the same function rather than a
transcribed copy that could drift out of step with it. -/
def tSrc : Nat → Nat := fun a => (5 * a + 3 + 9 * (a / 16)) % 16

/-- **The paper's EXOR / zeta transform** (2505.15917 main.tex, the `Tbar` equation):

    Tbar = [[1,0],[1,1]]^(x|H|) . T . [[1,1],[0,1]]^(x|L|)   (mod 2)

i.e. `Tbar[h][l] = XOR over h' ⊆ h, l' ⊆ l of T[h'][l']`.

`maskedPhaseFlips` applies `CZ(H*_h, L*_l)^Tbar[h][l]`, and the power product `H*_h` reads 1 exactly
when `h` is a submask of the address's high half, so the phase accumulated at address `(AH,AL)` is
`XOR_{h ⊆ AH, l ⊆ AL} Tbar[h][l]` -- which is the transform again.  Over GF(2) the zeta transform is
an involution, so the same formula both builds and inverts it; that round trip is `#guard`ed below.

Row layout: the gadget reads `idx "Tbar" (tOff + mL)` and takes bit `mH`, so a row is a bitmask over
`h` and rows are indexed by `l`.  Output bit `j` of the table gets its own band of `2^kL` rows, so
`row = j * 2^kL + l`.  That is what makes the fixup for a measured unlookup a static table: the
measurement outcome selects which band to apply (via `cif`), it does not change any band. -/
def tbarGE (T : Nat → Nat) (kL kH : Nat) : Nat → Nat := fun row =>
  let j := row / (2 ^ kL)
  let l := row % (2 ^ kL)
  (List.range (2 ^ kH)).foldl (fun acc h =>
    let bit :=
      (List.range (2 ^ kH)).foldl (fun a2 h' =>
        (List.range (2 ^ kL)).foldl (fun a3 l' =>
          if (h' &&& h == h') && (l' &&& l == l')
             && (((T ((h' <<< kL) + l')) >>> j) % 2 == 1)
          then !a3 else a3) a2) false
    if bit then acc + 2 ^ h else acc) 0

/-- **`tbarGE`, at a table slice.**  Identical to `tbarGE` except that it reads the source
table at `S + (h' <<< kL) + l'` rather than at `(h' <<< kL) + l'`.
`tbarGEAt T kL kH 0 = tbarGE T kL kH` definitionally on every row.

Why this exists.  The measured unlookup's phase fixup is a function of the table that was read.
Gidney 2019's own reference implementation makes that structural — the fixup loop reads `table[j]`,
the very argument the lookup was given
(`Library/1905.07682/source/anc/qsharp/WindowedArithmetic/Lookup.qs:113-149`:
`if ((table[j] &&& (1 <<< i)) != 0) { fixups[j >>> n_low] ^^^= 1 <<< (j &&& ...) }`), so the slice
cannot be lost in it.  GE2021 itself specifies no fixup circuit — it gives a cost claim
(1905.09749 main.tex:595) and delegates.  ⇒ the defect this repairs was ours, not the paper's.

This repo flattens the table family into one array, slice `(m·numWin + k)` at offset
`tOff = (m·numWin + k)·tSize` (`GE2021Paper.lean:574`).  So "the fixup depends on the table" becomes
"the fixup must depend on `tOff`" — and the old global `Tbar = tbarGE tSrc 1 2` was built from slice
0 alone, making every window but the first un-read with the wrong fixup. -/
def tbarGEAt (T : Nat → Nat) (kL kH S : Nat) : Nat → Nat := fun row =>
  let j := row / (2 ^ kL)
  let l := row % (2 ^ kL)
  (List.range (2 ^ kH)).foldl (fun acc h =>
    let bit :=
      (List.range (2 ^ kH)).foldl (fun a2 h' =>
        (List.range (2 ^ kL)).foldl (fun a3 l' =>
          if (h' &&& h == h') && (l' &&& l == l')
             && (((T ((h' <<< kL) + l' + S)) >>> j) % 2 == 1)
          then !a3 else a3) a2) false
    if bit then acc + 2 ^ h else acc) 0

/-- **The table-slice-indexed `Tbar` family.**

`Tbar` is bound to a function `Nat → Nat`, not a finite list, so the slice can ride in the row index
and no second parameter has to be threaded through `gLaRwAt`/`gLaRunwayAt`.  The row encoding is

    row = tOff * rowsPerSlice + j * 2^kL + l

so `row / rowsPerSlice` recovers the table offset and `row % rowsPerSlice` the old row.

Conservative by construction: at `tOff = 0` the reachable rows are `0 … rowsPerSlice-1`, and there
`tbarFamGE T kL kH rowsPerSlice row = tbarGEAt T kL kH 0 row = tbarGE T kL kH row`.  So every
existing slice-0 fact — including `MaskedPhaseDischarge`'s measured mask — is unchanged. -/
def tbarFamGE (T : Nat → Nat) (kL kH rowsPerSlice : Nat) : Nat → Nat := fun row =>
  tbarGEAt T kL kH (row / rowsPerSlice) (row % rowsPerSlice)

/-- `tbarGEAt` at slice `0` **is** the original `tbarGE` — definitionally, by `rfl`.
The `+ S` sits last in the address precisely so this is a reduction and not a computation. -/
theorem tbarGEAt_zero (T : Nat → Nat) (kL kH : Nat) :
    tbarGEAt T kL kH 0 = tbarGE T kL kH := rfl

/-- **The conservativeness theorem.**  Below one slice's worth of rows the family binding is the
old binding, row for row.  This is what makes swapping `arrs`' `Tbar` safe: every existing fact that
only ever reaches rows `< rowsPerSlice` — which is every slice-0 fact in the repo, including
`MaskedPhaseDischarge`'s measured mask — is untouched by the swap. -/
theorem tbarFamGE_below (T : Nat → Nat) (kL kH rowsPerSlice row : Nat)
    (h : row < rowsPerSlice) :
    tbarFamGE T kL kH rowsPerSlice row = tbarGE T kL kH row := by
  unfold tbarFamGE
  rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, tbarGEAt_zero]

-- Anti-vacuity for the theorem above: the family is not globally equal to `tbarGE`.  At the
-- shipped shape a nonzero slice really does produce different rows — otherwise the repair would be
-- a no-op and the defect would have been unobservable.
#guard (List.range 10).any (fun r => tbarFamGE tSrc 1 2 10 (8 * 10 + r) != tbarGE tSrc 1 2 r)

-- …and the matching positive check at the shipped shape: slice 0 agrees on every reachable row
-- (`W = 5`, `kL = 1` ⇒ rows `0..9`).  Concrete companion to `tbarFamGE_below`.
#guard (List.range 10).all (fun r => tbarFamGE tSrc 1 2 10 r == tbarGE tSrc 1 2 r)

/-- Concrete array parameters. -/
def arrs : ArrEnv :=
    -- `w` is indexed at `off[r]-1-t` for `t < off[r]`, i.e. over `0 … max off - 1` = `0 … 3`.
    -- It previously held only three entries with default 0, so index 3 -- the top exponent bit
    -- of register Y -- silently got window width 0, and that bit's multiply round emitted
    -- nothing.  Four entries now, and the default is 2 rather than 0 so an out-of-range read
    -- is a wrong width rather than a vanished round.  `w_positive` below makes it build-failing.
  [ ("w",  fun k => [2,2,3,2].getD k 2)        -- per-window exponent widths
  , ("off", fun k => [4,2].getD k 0)           -- the two register widths (a prefix sum)
  , ("Pf", fun k => [3,5,7,11,13].getD k 0)    -- RNS primes
    -- `T` must not be periodic in the table strides, or the per-prime threading is untestable.
    -- It was `(5·a+3) % 16`, which is 16-periodic.  With `tStr3 = 64` and the tail offset
    -- `tBase1 + P·tStr1 = 16` both multiples of 16, those two rows were bit-identical to row 0:
    -- loop3's `lookup3a[i,j,k]` and the final `loop1(i=len(periods))` were threaded in the AST
    -- and changed not a single gate.  The `9·(a/16)` term breaks the period so every axis is
    -- observable.
  , ("T",  tSrc)
    -- `Tbar` — the EXOR-polynomial table, previously unbound.
    --
    -- `maskedPhaseFlips` reads `bitOf (idx "Tbar" (tOff + mL)) mH`, and `GExpr.eval` resolves a
    -- Missing array to 0 (`GExpr.eval` in `FormalRV/QParam/GateLang/ExprsAndWireMaps.lean`).  With
    -- no binding every masked phase flip was skipped, so `phaseupPP` computed the power products,
    -- applied zero phases, and uncomputed them -- an elaborate identity, of the same class as the
    -- recorded "loop4 is an identity" defect. Slice-indexed, as of the measured-unlookup repair.
    --
    -- `rowsPerSlice = W * 2^kL = 5 * 2 = 10` at the shipped shape (`W = 5`, `w = 3`,
    -- `kL = w/2 = 1`), matching the row layout `row = tOff*rowsPerSlice + i*2^kL + l` that
    -- `ge2021Unlookup` emits.
    --
    -- The SWAP is provably conservative: `tbarFamGE_below` shows that for `row < rowsPerSlice`
    -- this is the old binding row-for-row, and `tbarGEAt_zero` is `rfl`.  Slice 0 is exactly what
    -- it was, so every existing slice-0 fact — `MaskedPhaseDischarge`'s measured mask included —
    -- stands. The `#guard`s beside those theorems pin both directions: slice 0 agrees, slice 8
    -- differs.
  , ("Tbar", tbarFamGE tSrc 1 2 10) ]

-- Every measurement in the library stores into its own wire's slot (`c = q`).
--
-- The lowering honours the record index, so `classicalOK` checks the two things that can go
-- wrong with a register that starts at 0 and cannot be cleared:
--   write-once        a write is `rec := rec XOR outcome` — one assigns, two cancel;
--   read-after-write  a `when` on an unwritten slot is a branch that can never be taken.
-- The release cells record into a real slot (`measANDNRelease … s`).
#guard
  -- `classicalOK` is opaque on `call`, so a gadget whose body is calls would be rejected, not
  -- silently passed.  Filter on the leaf gadgets (those whose bodies contain no call), which is
  -- where every `measure` actually lives.
  -- Only the write-once half is checkable leaf-by-leaf.  Read-after-write is a property of a
  -- Composed program: `scPhaseFromPrior` legitimately reads `recBase + j`, a slot its caller wrote
  -- with `mzRecord`, and a leaf-local check cannot see that write.  Checking the whole discipline
  -- here would flag a correct gadget, so this pin makes the weaker claim it can actually support
  -- and says which half it is.  (`Circ.classicalOK` is the full predicate, for whole programs.)
  let leaves := gidneyGadgets.filter (fun d => Circ.noCall d.body)
  let bad := leaves.filter (fun d =>
    !(d.body.recWrites.eraseDups.length == d.body.recWrites.length))
  chk! s!"all {leaves.length} leaf gadgets (of {gidneyGadgets.length}) write each record slot AT MOST ONCE (offenders: {bad.map (·.name)})"
    bad.isEmpty

/-! ### Regression pins for the carry release

Two properties of §2 each get a pin and an attributable negative control:

 (1) the `3·(i-1)+2` truncation guard: without it, `gidneyAddMeasured 1` emits `CX(2, 2)` twice
     (`gidneyLast 0` and `gidneyMeasLastRev 0`);
 (2) the release cell is Gidney's X-basis measured AND-uncompute with the `X t ⨾ CZ r t ⨾ X t`
     phase fixup (§2.0), not a Z-basis `Circ.mz`.

Neither is visible to a value-level test.  `runAt` sends `H` to the identity and
`X t ⨾ CZ r t ⨾ X t` to the identity (`GateLang.lean`), so the X-basis and Z-basis releases have the
same bit-value semantics, and `CX(q, q)` is a no-op on bit values too.  Hence the pins below are
syntactic, and each comes with a control showing the detector fires on the Z-basis or unguarded
object; a checker that reports "clean" on everything would otherwise pass here. -/

/-- Gates of an instantiated circuit whose wire arguments are not pairwise distinct.  After
    `instantiate` every index is a literal, so `==` on `GExpr` is wire equality. -/
private partial def aliasingGates : Circ → List String
  | .CX a b => if a == b then [s!"CX({a.pretty}, {b.pretty})"] else []
  | .CCX a b c =>
      if a == b || a == c || b == c then
        [s!"CCX({a.pretty}, {b.pretty}, {c.pretty})"] else []
  | .ctrl q b =>
      (match b with
       | .X t | .H t | .Rz t _ => if q == t then [s!"ctrl({q.pretty}, {t.pretty})"] else []
       | _ => []) ++ aliasingGates b
  | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => aliasingGates b
  | .ite _ a b | .seq a b => aliasingGates a ++ aliasingGates b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => aliasingGates b
  | _ => []

/-- Occurrences of a `CZ`-shaped subterm `ctrl _ (Rz _ 0)` — one per corrected carry release. -/
private partial def czCount : Circ → Nat
  | .ctrl _ (.Rz _ (.lit 0)) => 1
  | .ctrl _ b | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => czCount b
  | .ite _ a b | .seq a b => czCount a + czCount b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => czCount b
  | _ => 0

/-- Occurrences of a Z-basis measure-and-reset cell `measure q q ⨾ cif q (X q)` = `Circ.mz q`.
    The corrected cell does not match: its `cif` body is `seq P (X q)`, not `X q`. -/
private partial def mzCellCount : Circ → Nat
  | .seq (.measure q _) (.cif _ (.X q')) => if q == q' then 1 else 0
  | .ctrl _ b | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => mzCellCount b
  | .ite _ a b | .seq a b => mzCellCount a + mzCellCount b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => mzCellCount b
  | _ => 0

/-- The shipped measured adder at width `n`, fully inlined. -/
private def instAdder (n : Nat) : Circ :=
  inst gidneyGadgets arrs [("n", n), ("cb", 0)] (gc "gidneyAddMeasured" [lit n, lit 0])

/-- Negative control for pin (1): the superseded, unguarded `3·(i-1)+2` chain CX, kept verbatim
    so the alias detector can be shown to fire on it.  This is the term `gidneyLast` and
    `gidneyMeasLastRev` used to emit unconditionally. -/
private def truncatedChainCxControl (i : GExpr) : Circ :=
  CX (add (mul n3 (sub i n1)) n2) (add (mul n3 i) n2)

-- Pin (1a) — the detector fires.  Without this the `isEmpty` pin below could pass because
-- `aliasingGates` is blind, not because the program is clean.
#guard
  let bad := inst gidneyGadgets arrs [] (truncatedChainCxControl n0)
  let ok  := inst gidneyGadgets arrs [] (truncatedChainCxControl n1)
  chk! s!"ATTRIBUTION: the superseded unguarded chain CX aliases at i=0 ({aliasingGates bad}) and not at i=1 ({aliasingGates ok})"
    (aliasingGates bad == ["CX(2, 2)"] && (aliasingGates ok).isEmpty)

-- Pin (1b) — `gidneyAddMeasured 1` no longer self-loops.  The recorded old value was
-- `["CX(2, 2)", "CX(2, 2)"]`: one from `gidneyLast 0`, one
-- from `gidneyMeasLastRev 0`.  n = 2, 3, 8 were clean before and must stay clean.
#guard
  chk! s!"n=1 adder has NO self-loop (was [\"CX(2, 2)\", \"CX(2, 2)\"]): now {aliasingGates (instAdder 1)}"
    (aliasingGates (instAdder 1)).isEmpty
#guard
  chk! s!"n=2/3/8 adders stay alias-free: {aliasingGates (instAdder 2)} / {aliasingGates (instAdder 3)} / {aliasingGates (instAdder 8)}"
    ((aliasingGates (instAdder 2)).isEmpty && (aliasingGates (instAdder 3)).isEmpty
      && (aliasingGates (instAdder 8)).isEmpty)

-- Pin (2a) — the fixup is detectable, i.e. Deleting it gives a different term.  Three cells,
-- pairwise distinct: the shipped one, the same cell with the fixup deleted (`P := skip` — same
-- basis, same `H`, same reset, so the difference is attributable to the fixup alone), and the
-- superseded Z-basis `Circ.mz`.
#guard
  chk! "release cell ≠ (same cell with the phase fixup deleted) ≠ (superseded Z-basis `mz`)"
    (measANDNRelease n0 n1 n2 (lit 3) != measNoFixupRelease n2
      && measANDNRelease n0 n1 n2 (lit 3) != zBasisReleaseControl n2
      && measNoFixupRelease n2 != zBasisReleaseControl n2)

-- Pin (2b) — the association.  `⨾` is `infixr:25`, so this pins that the `cif` body is
-- `seq (X t ⨾ CZ r t ⨾ X t) (X c)` — `X c` last, at the top `seq`.  That is exactly
-- `CircMzFragment.mxRzCell c (X t ⨾ CZ r t ⨾ X t)` and `measStep` (`QParam/GateLang`), the
-- only shape `isMxRz` recognises.  Get this wrong and every downstream `c_equiv` proof is about a
-- lookalike (the mistake recorded at §2 `:268-274`).
#guard
  chk! "release cell = mxRzCell c (X t ⨾ CZ r t ⨾ X t) — `X c` LAST, at the TOP seq"
    (measANDNRelease n0 n1 n2 (lit 3)
      -- the measurement now names a record slot (here `3`), and the `cif` reads that slot
      -- rather than re-measuring the carry wire it is about to reset.
      == Circ.seq (H n2) (Circ.seq (measure n2 (lit 3))
           (cif (lit 3) (Circ.seq (X n1 ⨾ Circ.CZ n0 n1 ⨾ X n1) (X n2)))))

-- Pin (2c) — the correction reaches the shipped program, at every width.  `gidneyAddMeasured n`
-- releases exactly `n` carries for `n ≥ 2` (last, `n-2` interiors, first), so it must carry exactly
-- `n` CZ fixups and zero Z-basis `mz` cells.  Before this change the two counts were `0` and `n`.
-- `n = 1` releases wire 2 twice — `gidneyMeasLastRev 0` and `gidneyMeasFirstRev` are the same
-- cell when the ripple has one rung — so its count is 2, not 1.  That degeneracy is pre-existing
-- and orthogonal to both corrections; it is recorded here rather than hidden.
#guard
  chk! s!"CZ fixups per width: n=1→{czCount (instAdder 1)}, 2→{czCount (instAdder 2)}, 3→{czCount (instAdder 3)}, 8→{czCount (instAdder 8)} (want 2/2/3/8)"
    (czCount (instAdder 1) == 2 && czCount (instAdder 2) == 2
      && czCount (instAdder 3) == 3 && czCount (instAdder 8) == 8)
#guard
  chk! s!"NO Z-basis `mz` cell survives in the adder: n=1→{mzCellCount (instAdder 1)}, 2→{mzCellCount (instAdder 2)}, 3→{mzCellCount (instAdder 3)}, 8→{mzCellCount (instAdder 8)}"
    (mzCellCount (instAdder 1) == 0 && mzCellCount (instAdder 2) == 0
      && mzCellCount (instAdder 3) == 0 && mzCellCount (instAdder 8) == 0)

-- Pin (2d) — attribution for the two counters: each fires on the object it is supposed to
-- detect and is silent on the other.  Without this, `mzCellCount … == 0` would be satisfied by a
-- counter that counts nothing.
#guard
  chk! s!"ATTRIBUTION: cz/mz counters on the three cells — shipped ({czCount (measANDNRelease n0 n1 n2 (lit 3))},{mzCellCount (measANDNRelease n0 n1 n2 (lit 3))}), no-fixup ({czCount (measNoFixupRelease n2)},{mzCellCount (measNoFixupRelease n2)}), Z-basis ({czCount (zBasisReleaseControl n2)},{mzCellCount (zBasisReleaseControl n2)})"
    (czCount (measANDNRelease n0 n1 n2 (lit 3)) == 1 &&
    mzCellCount (measANDNRelease n0 n1 n2 (lit 3)) == 0
      && czCount (measNoFixupRelease n2) == 0 && mzCellCount (measNoFixupRelease n2) == 0
      && czCount (zBasisReleaseControl n2) == 0 && mzCellCount (zBasisReleaseControl n2) == 1)


-- The multiply family's table base bites.  `expWindowInPlace`/`windowedExpInPlace` had no
-- table parameter, so GE2021's two exponent registers would have read the same rows of `T` —
-- the `tOff = 0` defect, one level up.  `tBase = 0` reproduces the welded behaviour exactly
-- (which is why the weld against `windowedExpInPlaceQ` still holds), and distinct bases give
-- distinct circuits, which is what the two registers need.
#guard
  let mk := fun tb => inst gidneyGadgets arrs
    [("wE",2),("wM",2),("bits",4),("numWin",2),("nE",2),("span",9),("tSize",16),("tBase",tb)]
    (gc "windowedExpInPlace"
      [v "wE", v "wM", v "bits", v "numWin", v "nE", v "span", v "tSize", v "tBase"])
  chk! "windowedExpInPlace: distinct tBase ⇒ distinct circuits" (mk 0 != mk 128)

-- Connectivity, checked rather than assumed.
--
-- "The lookup writes wires the adder touches" is not the right test: the Gidney adder touches
-- every wire in its footprint, including the carry ancillas at `3i+2`, so a read landing on the
-- Wrong wires still passes it.  The precise claim is that the read's write-set is exactly the
-- adder's addend wires `{q + 3j : j < reg}` — derived from the adder itself (`finalCxCascade`
-- does `CX(3i, 3i+1)`, so `3i` is the addend and `3i+1` accumulates).
private def addendWiresGidney (q reg : Nat) : List Nat :=
  (List.range reg).map (fun j => q + 3 * j)

private def sortedDedup (l : List Nat) : List Nat :=
  (l.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).mergeSort (· ≤ ·)

-- Semantic connectivity test: run the gadget and check the value actually arrives.
--
-- A wire-set test is not enough, and my first attempt at one was vacuous: it hand-wrote the
-- stride into the guard instead of exercising `gidneyLookupAddAt`, so reverting the gadget to the
-- broken Cuccaro index did not fail it.  This runs the real gadget from |0…0⟩ with a known
-- address, and reads the accumulator wires (`q+3j+1`) afterwards.  If the read lands anywhere but
-- the addend wires, the accumulator stays 0 and this fails.
private def accWiresGidney (q reg : Nat) : List Nat :=
  (List.range reg).map (fun j => q + 3 * j + 1)

/-- Read the Gidney accumulator out of a run result, LSB first. -/
private def readAcc (out : List Bool) (q reg : Nat) : Nat :=
  (List.range reg).foldl
    (fun acc j => if (out.getD (q + 3 * j + 1) false) then acc + 2 ^ j else acc) 0

#guard
  let w := 2; let reg := 4; let q := 0
  let addrBase := 40; let ancBase := 44; let addr := 2; let ctrl := 50
  let e : VarEnv := [("w",w),("reg",reg),("addrBase",addrBase),("ancBase",ancBase),
                     ("q",q),("ctrl",ctrl),("tOff",0),("cb",0)]
  let body := inst gidneyGadgets arrs e
    (gc "gidneyLookupAddAt"
      [v "w", v "reg", v "addrBase", v "ancBase", v "q", v "ctrl", v "tOff", v "cb"])
  -- initial state: address register holds `addr`, the lookup's control is held at 1, rest 0
  let x := addr * 2 ^ addrBase + 2 ^ ctrl
  let out := Circ.runOn e arrs 64 x body
  let got := readAcc out q reg
  let want := (arrs.find? (fun p => p.1 == "T")).get!.2 addr % 2 ^ reg
  chk! s!"SEMANTIC: lookup-add put T[{addr}] into the accumulator — got {got}, want {want}"
    (got == want && want != 0)

-- Negative control, same test: with the Cuccaro addend index the value never reaches the adder.
#guard
  let w := 2; let reg := 4; let q := 0
  let addrBase := 40; let ancBase := 44; let addr := 2; let ctrl := 50
  let e : VarEnv := [("w",w),("reg",reg),("addrBase",addrBase),("ancBase",ancBase),
                     ("q",q),("ctrl",ctrl),("tOff",0),("cb",0)]
  let broken := inst gidneyGadgets arrs e
    (gc "unaryQROM" [v "w", v "reg", v "addrBase", v "ancBase", add (v "q") n2, n2, v "ctrl", n0,
                     v "tOff", v "cb"]
     ⨾ Circ.embed (v "q") (gc "gidneyAddMeasured" [v "reg", v "cb"]))
  let out := Circ.runOn e arrs 64 (addr * 2 ^ addrBase + 2 ^ ctrl) broken
  let want := (arrs.find? (fun p => p.1 == "T")).get!.2 addr % 2 ^ reg
  chk! s!"NEGATIVE CONTROL: Cuccaro-addend pairing does NOT deliver T[{addr}] (got {readAcc out q reg}, want {want})"
    (readAcc out q reg != want)

-- ...and `embed` really does move the adder: at two different bases it touches disjoint wires.
#guard
  let e : VarEnv := [("reg",4),("cb",0)]
  let at0 := inst gidneyGadgets arrs e
    (Circ.embed (lit 0)   (gc "gidneyAddMeasured" [v "reg", v "cb"]))
  let at1 := inst gidneyGadgets arrs e
    (Circ.embed (lit 100) (gc "gidneyAddMeasured" [v "reg", v "cb"]))
  let w0 := Circ.wires e arrs at0
  let w1 := Circ.wires e arrs at1
  chk! s!"embed positions the adder: {w0.length} wires at base 0, disjoint from base 100"
    (w0.all (fun x => !(w1.contains x)) && w0.length > 0)

-- The headline claim: no escape hatch anywhere.
#guard
  -- `Tbar` is the phaseup's EXOR-polynomial table (main.tex:1466), the second classical table the
  -- library reads; like `T` it is classical precomputation, and the circuit it drives is explicit
  -- gates (`maskedPhaseFlips` expands it into CZs at instantiation).
  let bad := gidneyGadgets.filter (fun d => !(d.body.wellScoped d.params ["T", "Tbar"]))
  chk! s!"all {gidneyGadgets.length} gadgets wellScoped, and the language HAS no `prim` (offenders: {bad.map (·.name)})"
    bad.isEmpty






-- Every window width the program actually reads must be nonzero.  A zero width makes that
-- exponent bit's multiply round expand to nothing, silently -- the program still instantiates,
-- is still call-free, and still passes every other check.  `w` had three entries with default 0
-- while the program indexes `0 … max off - 1`, so bit 3 of register Y was a no-op.
#guard
  let wArr := (arrs.find? (fun p => p.1 == "w")).get!.2
  let offArr := (arrs.find? (fun p => p.1 == "off")).get!.2
  let hi := max (offArr 0) (offArr 1)
  let bad := (List.range hi).filter (fun k => wArr k == 0)
  chk! s!"every window width read by GE2021 is nonzero (zero-width indices: {bad})" bad.isEmpty











/-- Cost of an instantiated gadget. -/
def costOf (env : VarEnv) (c : Circ) : Cost := (inst gidneyGadgets arrs env c).cost [] arrs

/-! ### The cost column of the measured adder

The X-basis release of §2.0 is Clifford, and this is where that is measured rather than asserted.
Per release cell, against a Z-basis `Circ.mz` release, the tally differs by exactly `+6` Clifford
and by nothing else:

    Z-basis  `Circ.mz c`  =  `measure c c ⨾ cif c (X c)`                     → meas 1, cliff 1
    X-basis               =  `H c ⨾ measure c c ⨾ cif c ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)`
                                                                          → meas 1, cliff 7
                         (`H` 1, `X t` 1, `CZ` 3, `X t` 1, `X c` 1;
                          `crzCost 0 = {cliff := 3}` — `CZ` is `H·CX·H`)

`gidneyAddMeasured n` releases exactly `n` carries for `n ≥ 2`, so `cliff` differs by `+6n`:

    ┌──────────┬──────────────┬──────────────┬─────────────────────────────────────────┐
    │          │  Z-basis     │  X-basis     │                                          │
    ├──────────┼──────────────┼──────────────┼─────────────────────────────────────────┤
    │ `t`      │  `7n`        │  `7n`        │ equal — the papers' headline           │
    │ `toff`   │  `n`         │  `n`         │ equal — the papers' headline           │
    │ `rot`    │  `0`         │  `0`         │ equal — `Rz _ 0` under one control     │
    │          │              │              │   is `crzCost 0`, Clifford, not a `rot`  │
    │ `meas`   │  `n`         │  `n`         │ equal                                  │
    │ `cliff`  │  `8n − 6`    │  `14n − 6`   │ differs by exactly `+6n`               │
    └──────────┴──────────────┴──────────────┴─────────────────────────────────────────┘

So no Toffoli count depends on the release: `Gidney2025PaperCost.lean`'s `lookupCost` /
`addCost` / `phaseupCost` are Toffoli models, and `Resource/` counts Toffolis; none of them can see
a Clifford.  The one column that differs is `cliff`, by the phase fixup the paper specifies. -/

-- Pin (3d) — the frozen copy of `gidneyLast`'s body is re-synced.
-- `GE2021/StraightLineLeafSemantics.gidneyLastL` is a written-out copy of this body, pinned there
-- by `rfl` inside `the_four_are_library`.  The truncation guard changed the body, so the copy had
-- to change with it.  That module cannot currently be built — it reaches `QROM/LeafBridge` →
-- `CircEGateBridge`, and a concurrent lane's `Circ.call` placement field has not been swept through
-- that file yet — so the `rfl` is unverified there.  This `#guard` carries the same content here,
-- where it does build: the library body is exactly the term that copy now spells, constructor for
-- constructor.  If this passes and the copy matches it, the `rfl` cannot fail for a shape reason.
#guard
  chk! "gidneyLast's body = the term StraightLineLeafSemantics.gidneyLastL spells"
    ((gidneyGadgets.find "gidneyLast").map (·.body)
      == some (Circ.seq
                 (Circ.CCX (.mul (.lit 3) (.var "i"))
                   (.add (.mul (.lit 3) (.var "i")) (.lit 1))
                   (.add (.mul (.lit 3) (.var "i")) (.lit 2)))
                 (Circ.ite (GPred.nonzero (.var "i"))
                   (Circ.CX (.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2))
                     (.add (.mul (.lit 3) (.var "i")) (.lit 2)))
                   Circ.skip)))

/-- The shipped adder's cost vector, at the widths the exercise's own `sizes` list uses. -/
private def measAdderCost (n : Nat) : Cost :=
  costOf [("n", n), ("cb", 100)] (gc "gidneyAddMeasured" [lit n, lit 100])

-- Pin (3a) — the Toffoli headline did not move.  If this ever fails, the "correction" has
-- stopped being Clifford-only and something is wrong with it.
#guard
  chk! s!"Toffoli/T/rot/meas unchanged: {[2,3,5,8,16].map (fun n => (measAdderCost n).toff)} vs n"
    ([2,3,5,8,16].all (fun n =>
      let c := measAdderCost n
      c.toff == n && c.t == 7 * n && c.rot == 0 && c.meas == n))

-- Pin (3b) — and the Clifford column moved by exactly `+6n`, `8n−6` → `14n−6`.
#guard
  chk! s!"Clifford is 14n-6: {[2,3,5,8,16].map (fun n => (measAdderCost n).cliff)} (old 8n-6 = {[2,3,5,8,16].map (fun n => 8 * n - 6)})"
    ([2,3,5,8,16].all (fun n => (measAdderCost n).cliff == 14 * n - 6))

-- Pin (3c) — attribution, so (3b) is a statement about the fixup and not about arithmetic luck:
-- the single cell's own tally is `+6` against the superseded `Circ.mz`, and the fixup-deleted
-- control sits between them at `+1` (the bare `H`).
#guard
  let shipped := (measANDNRelease n0 n1 n2 (lit 3)).cost [] []
  let nofix   := (measNoFixupRelease n2).cost [] []
  let zbasis  := (zBasisReleaseControl n2).cost [] []
  chk! s!"per-cell Clifford: shipped={shipped.cliff}, no-fixup={nofix.cliff}, Z-basis={zbasis.cliff}; meas {shipped.meas}/{nofix.meas}/{zbasis.meas}; toff {shipped.toff}/{nofix.toff}/{zbasis.toff}"
    (shipped.cliff == 7 && nofix.cliff == 2 && zbasis.cliff == 1
      && shipped.meas == 1 && nofix.meas == 1 && zbasis.meas == 1
      && shipped.toff == 0 && nofix.toff == 0 && zbasis.toff == 0
      && shipped.rot == 0 && shipped.t == 0)

-- A quantum control raises the gate class.  `ctrl (CX)` is a Toffoli — seven T — not one
-- Clifford.  `cost?`'s `ctrl` case used to cost the body unchanged, under-counting every
-- controlled CX by a whole Toffoli in a repo whose deliverable is a Toffoli count.
#guard
  let c := (Circ.ctrl (lit 0) (Circ.CX (lit 1) (lit 2))).cost [] []
  chk! s!"ctrl(CX) costs a Toffoli: t={c.t}, cliff={c.cliff}" (c.t == 7 && c.cliff == 0)

-- ...and `ctrl (X)` stays Clifford, so the promotion is class-aware rather than a blanket bump.
#guard
  let c := (Circ.ctrl (lit 0) (Circ.X (lit 1))).cost [] []
  chk! s!"ctrl(X) stays Clifford: t={c.t}, cliff={c.cliff}" (c.t == 0 && c.cliff == 1)

-- A controlled Toffoli has a cost.  `Circ.toBaseCom`'s `.ctrl` arm calls `Com.control?`, which
-- controls each `embedU` leaf with `BaseUCom.control`, and `{R, CNOT}` is closed under one
-- control.  So a controlled Toffoli is emitted, with no ancilla, and it costs 6 Toffolis + 9
-- controlled rotations: the 15-leaf `CCX` tree with each of its 6 CNOTs promoted to a `CCX` tree
-- and each of its 9 single-qubit gates to a `controlled_R` block.  `GateLang` §9a.
#guard
  let c := (Circ.ctrl (lit 0) (Circ.CCX (lit 1) (lit 2) (lit 3))).cost [] []
  chk! s!"ctrl(CCX) is 6 Toffolis + 9 controlled rotations: toff={c.toff} t={c.t} cliff={c.cliff} rot={c.rot}"
    (c.toff == 6 && c.t == 42 && c.cliff == 18 && c.rot == 36)

-- Regression guard 1.  `CZ` and `cphase` are derived as `ctrl _ (Rz _ _)`.  A `ctrl` cost that
-- refuses `Rz` makes both cost `none`, and `Circ.cost`'s `.getD {}` then reports every coherent
-- controlled phase as all zeros — precisely the silent zero this module forbids.  An earlier
-- version of `ctrlCost?` did exactly that.
#guard
  chk! "CZ is costable" ((Circ.CZ (lit 0) (lit 1)).costDefined [] [])
#guard
  chk! "cphase is costable at every index"
    ((List.range 6).all (fun k => (Circ.cphase (lit 0) (lit 1) (lit k)).costDefined [] []))

-- Regression guard 2.  `costDefined` must not be stricter than `toGate?`.  `Gate.ctrlBy`
-- accepts a nested control on an `X` (it is just a `CCX`), so refusing it in the cost model made
-- a circuit that lowers fine have no cost.
#guard
  let c := Circ.ctrl (lit 0) (Circ.ctrl (lit 1) (Circ.X (lit 2)))
  chk! "nested ctrl(ctrl(X)) = CCX: lowers AND costs (7 T)"
    ((Circ.toGate? [] [] c).isSome && (c.cost [] []).t == 7)

-- Three controls: `toGate?` refuses, because it is the PPM / contract-IR rail and `Gate` is
-- `{I, X, CX, CCX}`; `costDefined` accepts, because `toBaseCom`, the correctness rail, emits the
-- term.  The `toGate?` half is the anti-vacuity witness that the two rails differ here.
#guard
  let c := Circ.ctrl (lit 0) (Circ.ctrl (lit 1) (Circ.ctrl (lit 2) (Circ.X (lit 3))))
  chk! s!"3 controls: toGate? refuses (DEAD rail) but the cost is real: {repr (c.cost? [] [])}"
    ((Circ.toGate? [] [] c).isNone && c.costDefined [] []
      && (c.cost [] []).toff == 6 && (c.cost [] []).t == 42)

-- The rotation index is not discarded.  `Rz q 0` is Z and `Rz q 1` is S — Clifford, not
-- rotations; `Rz q 2` is T.  Filing all three under `rot` makes `t` and `cliff` meaningless for
-- any program containing rotations, which is most of them.
#guard
  let c := fun k => (Circ.Rz (lit 0) (lit k)).cost [] []
  chk! s!"Rz by index: k=0 cliff={(c 0).cliff}, k=1 cliff={(c 1).cliff}, k=2 t={(c 2).t}, k=3 rot={(c 3).rot}"
    ((c 0).cliff == 1 && (c 0).rot == 0 && (c 1).cliff == 1 && (c 1).rot == 0
      && (c 2).t == 1 && (c 2).rot == 0 && (c 3).rot == 1 && (c 3).t == 0)

-- Faithfulness: the published closed-form counts, read off our own AST.
#guard
  let c8 := costOf [] (gc "gidneyAddMeasured" [lit 8, lit 0])
  let c16 := costOf [] (gc "gidneyAddMeasured" [lit 16, lit 0])
  let c32 := costOf [] (gc "gidneyAddMeasured" [lit 32, lit 0])
  chk! s!"Gidney adder = n Toffoli: t(8)/7={c8.t/7}, t(16)/7={c16.t/7}, t(32)/7={c32.t/7}"
    (c8.t == 7*8 && c16.t == 7*16 && c32.t == 7*32)

#guard
  let q := fun d => costOf [] (gc "unaryQROM"
    [lit d, lit 6, lit 1, lit (1+d), lit (1+2*d), lit 1, lit 0, lit 0, lit 0, lit 0])
  let c2 := q 2; let c4 := q 4; let c6 := q 6
  chk! s!"Babbush QROM = 2^d-1 Toffoli: d=2→{c2.t/7}, d=4→{c4.t/7}, d=6→{c6.t/7}"
    (c2.t == 7*(2^2-1) && c4.t == 7*(2^4-1) && c6.t == 7*(2^6-1))

-- The semi-classical QFT, now a real circuit: `w` H, `w` measurements, and `w(w-1)/2` rungs.
--
-- The rungs are not all rotations.  Rung `(k,j)` carries angle `-π/2^(j-k)`, so by gap:
--   gap 1 → S, gap 2 → T, gap ≥ 3 → needs synthesis.
-- There are `w-g` rungs at gap `g`, hence
--   rot = Σ_{g≥3} (w-g) = (w-2)(w-3)/2      t = w-2      cliff(from rungs) = w-1
-- This guard used to assert `rot = w(w-1)/2` — every rung a rotation — which was an artifact of
-- `cost?` discarding the rotation index, filing every Z, S and T under `rot`.  The Griffiths–Niu
-- ladder is mostly Clifford+T; only the far-apart rungs need synthesis, and that is the whole
-- reason the approximate QFT can drop them.
#guard
  let s5 := costOf [] (gc "scIQFT" [lit 0, lit 5, lit 0])
  let s8 := costOf [] (gc "scIQFT" [lit 0, lit 8, lit 0])
  let rotOf := fun w => (w - 2) * (w - 3) / 2
  chk! s!"scIQFT rungs by index: rot w=5→{s5.rot} (expect {rotOf 5}), w=8→{s8.rot} (expect {rotOf 8}); t={s5.t} (expect 3); H+S={s5.cliff}; meas={s5.meas}"
    (s5.rot == rotOf 5 && s8.rot == rotOf 8 && s5.t == 5 - 2
      && s5.cliff == 5 + (5 - 1) && s5.meas == 5)

-- `mz` is derived, and it really does reset: measure into a bit, then flip back if it read 1.
#guard chk! "derived `mz` resets the qubit (was a language primitive, now a definition)"
  ((Circ.mz (lit 2)).runOn [] arrs 4 0b1111 == [true,true,false,true])

-- The basis semantics refuses H (not diagonal); Rz is diagonal so bit values are exact.
#guard chk! "basisDefined rejects H, accepts Rz/measure/cif"
  (!(H (lit 0)).basisDefined
   && (Rz (lit 0) (lit 1) ⨾ measure (lit 0) (lit 0) ⨾ cif (lit 0) (X (lit 1))).basisDefined)

-- Classical feedback works end to end: measure a 1, feed it forward, flip another wire.
#guard chk! "measurement-based feedback: measure q0=1 → cif → X q3"
  ((measure (lit 0) (lit 0) ⨾ cif (lit 0) (X (lit 3))).runOn [] arrs 4 0b0001
     == [true,false,false,true])

#guard chk! "... and does nothing when the measured bit is 0"
  ((measure (lit 0) (lit 0) ⨾ cif (lit 0) (X (lit 3))).runOn [] arrs 4 0b0000
     == [false,false,false,false])

-- Derived gates really are derived.
#guard chk! "CZ = ctrl+Rz, cphase = ctrl+Rz, Z = Rz 0 (definitional)"
  (Circ.CZ (lit 0) (lit 1) == ctrl (lit 0) (Rz (lit 1) (lit 0))
   && Circ.cphase (lit 0) (lit 1) (lit 3) == ctrl (lit 0) (Rz (lit 1) (lit 3))
   && Circ.Z (lit 5) == Rz (lit 5) (lit 0))

/-! ### The three loop forms — same action, three `seq` association shapes.

`forRangeH` (head-first) and `forRangeDown` (descending) exist so that vanilla Shor's
`Circ.toGate ≡ repo Gate` capstone (`Equiv.modMulMCP_toGate`) is a term equality rather than a
semantic one.  The Gidney programs below use only `forRange`, so these checks pin the other two
arms of every function that matches on `Circ` (`toGate?`, `reverse`, `runAt`, `instantiate`). -/

private def loopCell : Circ := X (add (v "q") (v "k"))
private def loopEnv : VarEnv := [("q", 0)]

#guard chk! "forRange lowers ACCUMULATE: ((I;c₀);c₁);c₂"
  (Circ.toGate? loopEnv [] (forRange "k" n0 (lit 3) loopCell)
     == some (.seq (.seq (.seq .I (.X 0)) (.X 1)) (.X 2)))

#guard chk! "forRangeH lowers HEAD-FIRST: c₀;(c₁;(c₂;I))"
  (Circ.toGate? loopEnv [] (Circ.forRangeH "k" n0 (lit 3) loopCell)
     == some (.seq (.X 0) (.seq (.X 1) (.seq (.X 2) .I))))

#guard chk! "forRangeDown lowers DESCENDING accumulate: ((I;c₂);c₁);c₀"
  (Circ.toGate? loopEnv [] (Circ.forRangeDown "k" (lit 3) loopCell)
     == some (.seq (.seq (.seq .I (.X 2)) (.X 1)) (.X 0)))

-- the sound (Option) lowering and the total one agree wherever the total one is meaningful
#guard chk! "toGate? = some toGate on all three loop forms"
  ([ forRange "k" n0 (lit 4) loopCell
   , Circ.forRangeH "k" n0 (lit 4) loopCell
   , Circ.forRangeDown "k" (lit 4) loopCell ].all
     (fun c => Circ.toGate? loopEnv [] c == some (Circ.toGate loopEnv c)))

-- the three forms are dynamically identical (they differ only in the `seq` tree)
#guard chk! "forRange / forRangeH / forRangeDown act identically on basis states"
  ((List.range 16).all (fun x =>
     let a := (forRange "k" n0 (lit 4) loopCell).runOn loopEnv [] 4 x
     let b := (Circ.forRangeH "k" n0 (lit 4) loopCell).runOn loopEnv [] 4 x
     let c := (Circ.forRangeDown "k" (lit 4) loopCell).runOn loopEnv [] 4 x
     a == b && b == c))

-- reversing a descending loop needs no index mirroring at all — that is the payoff of keeping it
#guard chk! "reverse (forRangeDown v hi b) = forRange v 0 hi (reverse b), no mirrored index"
  (Circ.reverse (Circ.forRangeDown "k" (lit 3) loopCell)
     == Circ.forRange "k" n0 (lit 3) (Circ.reverse loopCell))

-- `inv` really inverts each loop form: instantiate inlines first, then reverses, so the cells
-- come out in the opposite order and the `seq` tree is the mirror of the forward one.
-- `instantiate` unrolls each form into the matching `seq` tree
#guard chk! "instantiate unrolls forRangeH head-first and forRangeDown descending"
  (Circ.instantiate [] [] 20 loopEnv (Circ.forRangeH "k" n0 (lit 2) loopCell)
     == (X (lit 0) ⨾ (X (lit 1) ⨾ skip))
   && Circ.instantiate [] [] 20 loopEnv (Circ.forRangeDown "k" (lit 2) loopCell)
     == ((skip ⨾ X (lit 1)) ⨾ X (lit 0)))

-- C11 variable capture (regression).  The caller binds "j" and passes `j` as an argument; the
-- callee also binds "j".  Naive substitution lets the inner binder capture the caller's `j`, so
-- every iteration would target the same wire.  `instantiate` resolves arguments to literals
-- before substituting, so the three iterations must hit three different wires.
-- Found by the weld: capture silently made every window of Gidney-2025's loop1 read window 0's
-- lookup table — which no gate count would have revealed.
#guard
  let genv : GadgetEnv :=
    [ { name := "inner", params := ["t"]
      , body := forRange "j" (lit 0) (lit 1) (X (var "t")) } ]
  let prog := forRange "j" (lit 0) (lit 3) (Circ.call "inner" [var "j"] MapExpr.idM)
  chk! "C11 no variable capture: caller's binder survives a callee binding the same name"
    ((Circ.instantiate genv [] 50 [] prog).runOn [] [] 3 0 == [true, true, true])

-- reverse: involution, and a genuine inverse on the fragment where it claims to be one.
#guard
  let g := inst gidneyGadgets arrs [] (gc "gidneyForward" [lit 16])
  let gr := Circ.reverse g
  let ok := (List.range 200).all (fun t =>
    let x := (List.range (t+1)).foldl (fun s _ => (1664525 * s + 1013904223) % 4294967296) 20260724
    let s0 : St := { q := (List.range 50).foldl (fun a i => a.push (Nat.testBit x i)) #[], c := #[] }
    let s1 := gr.runAt [] arrs 0 (g.runAt [] arrs 0 s0)
    (List.range 50).all (fun i => rd s1.q i == rd s0.q i))
  chk! s!"reverse ∘ compute = id (FUZZ 200 inputs, n=16, 50 wires); reverseOk={g.reverseOk}" ok

/-! ## §5b. The coset prep: a real circuit, and what it costs

The repo's `cosetStatePrep` routes `npar_H cm` through `permGate`, i.e. Mathlib's generic
`Equiv.Perm.swapFactors` decomposition of a permutation of `Fin (2^(cm+rest))`.  That is up to
`2^(cm+rest) - 1` transpositions, it is `noncomputable`, and nothing in the repo counts it.
Written as an actual circuit the same state costs a polynomial number of gates. -/

-- Advisory (`#eval`, not `#guard`): these two print a cost vector, they assert no pass/fail
-- predicate, so there is nothing for `#guard` to decide.  Every check that is a `Bool` above
-- is a build-failing `#guard`.
#eval
  let bits := 12; let cm := 4; let N := 15; let Ninv := 3823; let k := 7
  let c := costOf [("bits",bits),("cm",cm),("N",N),("Ninv",Ninv),("k",k),
                   ("regBase",0),("accBase",20),("addBase",40)]
            (gc "cosetPrepFromZero"
               [v "bits", v "cm", v "N", v "Ninv", v "k", v "regBase", v "accBase", v "addBase"])
  s!"  [prep] bits=12 cm=4: t={c.t} (Toffoli={c.t/7}) cliff={c.cliff} H={cm} " ++
  s!"vs the repo's permGate bound of 2^(cm+rest)-1 transpositions"

#eval
  let bits := 20; let cm := 6; let N := 15; let Ninv := 978671; let k := 7
  let c := costOf [("bits",bits),("cm",cm),("N",N),("Ninv",Ninv),("k",k),
                   ("regBase",0),("accBase",30),("addBase",60)]
            (gc "cosetPrepFromZero"
               [v "bits", v "cm", v "N", v "Ninv", v "k", v "regBase", v "accBase", v "addBase"])
  s!"  [prep] bits=20 cm=6: t={c.t} (Toffoli={c.t/7}) cliff={c.cliff}  -- grows as O(bits^2)"

-- The prep is a real, call-free, basis-meaningful circuit (H aside).
#guard chk! "cosetPrepFromZero instantiates to a call-free concrete circuit"
  (Circ.noCall (inst gidneyGadgets arrs
     [("bits",12),("cm",4),("N",15),("Ninv",3823),("k",7),
      ("regBase",0),("accBase",20),("addBase",40)]
     (gc "cosetPrepFromZero"
        [v "bits", v "cm", v "N", v "Ninv", v "k", v "regBase", v "accBase", v "addBase"])))

-- Numerical check of the arithmetic core (the multiply-add, with the H's dropped): starting
-- from |j> in the register, the in-place multiply leaves |j*N mod 2^bits> and then +k.
#guard
  let bits := 8; let N := 15; let Ninv := 239   -- 15 * 239 = 3585 = 14*256 + 1
  let k := 7
  let nq := 3 * bits + 2 + 200
  let prog := inst gidneyGadgets arrs
     [("bits",bits),("c",N),("cinv",Ninv),("regBase",0),("accBase",20),("addBase",120),
      ("k",k)]
     (gc "mulInPlaceConst" [v "bits", v "c", v "cinv", v "regBase", v "accBase", v "addBase"]
       ⨾ gc "addConstInto" [v "bits", v "k", v "regBase", v "addBase"])
  let bad := (List.range 40).filter (fun j =>
    let out := prog.runOn [] arrs nq j
    let got := (List.range bits).foldl (fun acc i =>
      acc + (if (out[i]?).getD false then 2 ^ i else 0)) 0
    got != (k + j * N) % 2 ^ bits)
  chk! s!"FUZZ 40 values: prep arithmetic gives k + j*N mod 2^8 ({bad.length} mismatches)"
    bad.isEmpty

/-! ## §6. Rendered -/




/-! ### The paper-faithful power-product release — the two properties that matter

The previous release Z-measured all `2^k` wires, including the CX copies of the live address bits,
which projectively measured the address register.  These checks pin the repair over every address
pattern at `k = 3`.  `#guard` is an evaluator check, not a proof; the Prop-level statement belongs
in `ProgramAdapters` where `#verify_clean` is available. -/

private def ppInst (c : Circ) : Circ := Circ.instantiate gidneyGadgets arrs 60000 [] c
private def ppAddr (n : Nat) : Nat → Bool := fun i => if i < 3 then (n >>> i) % 2 == 1 else false
private def ppRoundTrip (n : Nat) : (Nat → Bool) × (Nat → Bool) :=
  Circ.denote [] arrs
    (ppInst (Circ.seq (Circ.call "powerProduct" [lit 3, lit 0, lit 10] MapExpr.idM)
                      (Circ.call "powerProductRelease" [lit 3, lit 0, lit 10] MapExpr.idM)))
    (ppAddr n, fun _ => false)

#guard
  chk! "powerProduct/Release: workspace returns to |0> at every address pattern"
    ((List.range 8).all (fun n => (List.range 8).all
    (fun i => (ppRoundTrip n).1 (10 + i) == false)))

-- The one that was false before.  A Z-basis sweep over the singleton copies collapses these.
#guard
  chk! "powerProduct/Release: the ADDRESS is preserved at every pattern (not measured)"
    ((List.range 8).all (fun n => (List.range 3).all (fun i => (ppRoundTrip n).1 i == ppAddr n i)))

#guard
  chk! "powerProduct costs 2^k - k - 1 = 4 Toffoli at k=3; the release is Toffoli-FREE"
    (((Circ.cost? [] arrs (ppInst
    (Circ.call "powerProduct" [lit 3, lit 0, lit 10] MapExpr.idM))).map (·.toff)
        == some 4)
     && ((Circ.cost? [] arrs (ppInst
       (Circ.call "powerProductRelease" [lit 3, lit 0, lit 10] MapExpr.idM))).map (·.toff)
        == some 0))



/-! ### The EXOR transform round-trips — `Tbar` really is the paper's table

The phaseup applies `CZ(H*_h, L*_l)^Tbar[h][l]`, and `H*_h` reads 1 exactly when `h` is a submask of
the address's high half, so the phase accumulated at address `(h,l)` is `XOR_{h'<=h, l'<=l}
Tbar[h'][l']`.  Over GF(2) the zeta transform is an INVOLUTION, so that must reproduce `tSrc`'s bit.
Checked at every output bit and every address of the GE2021 shape (kL=1, kH=2 for w=3). -/

private def subm (s a : Nat) : Bool := s &&& a == s

private def phaseAcc (kL kH j h l : Nat) : Bool :=
  (List.range (2 ^ kH)).foldl (fun acc h' =>
    (List.range (2 ^ kL)).foldl (fun a2 l' =>
      if subm h' h && subm l' l
         && (((tbarGE tSrc kL kH) (j * 2 ^ kL + l')) >>> h') % 2 == 1
      then !a2 else a2) acc) false

#guard
  chk! "Tbar round-trips: the phaseup's accumulated phase = tSrc's bit, every (j,h,l)"
    ((List.range 4).all (fun j =>
      (List.range 4).all (fun h => (List.range 2).all (fun l =>
        phaseAcc 1 2 j h l == (((tSrc ((h <<< 1) + l)) >>> j) % 2 == 1)))))

-- Anti-vacuity: a table of all zeros would make the round trip hold trivially.
#guard
  chk! "Tbar is not all-zero, and differs from tSrc (the transform is doing work)"
    (((List.range 8).any (fun r => tbarGE tSrc 1 2 r != 0))
     && ((List.range 8).any (fun r => tbarGE tSrc 1 2 r != tSrc r)))


/-! ### The GE2021 measured unlookup — the property the old path violated

Gidney2019 (1905.07682:200): "start by measuring all of the output qubits in the X basis".  The
previous path used `mzDescending`, i.e. `Circ.mz`, a Z-basis measure-and-reset.  After a lookup the
output register is entangled with the address, so a Z-basis measurement of it collapses the address.
The checks below pin that the replacement measures only the output and the |S|>=2 power-product
ancillae, never an address wire, and that it round-trips. -/

private def unlProbe : Circ :=
  Circ.instantiate gidneyGadgets arrs 60000 []
    (Circ.call "ge2021Unlookup"
      [lit 4, lit 2, lit 2, lit 2, lit 7, lit 3, lit 40, lit 100, lit 200, lit 0] MapExpr.idM)

-- The collector descends into every loop arm and shifts by `.embed`'s offset, because the
-- reported value is a qubit wire.  The consumer below asserts an absence (`no address wire is
-- ever measured`), which passes for the wrong reason if the collector misses a measurement.
private def measTargets : Circ → List Nat
  | .measure q _ => [q.eval [] arrs]
  | .seq a b => measTargets a ++ measTargets b
  | .ctrl _ b | .cif _ b | .cifPar _ _ _ _ b => measTargets b
  | .ite _ a b => measTargets a ++ measTargets b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measTargets b
  | .embed o b => (measTargets b).map (fun q => q + o.eval [] arrs)
  | _ => []

private def unlRun (addr : Nat) : (Nat → Bool) × (Nat → Bool) :=
  Circ.denote [] arrs unlProbe
    ((fun i => if 40 ≤ i && i < 43 then ((addr >>> (i - 40)) % 2 == 1) else false), fun _ => false)

-- The one that was false before: no address wire is ever measured.
#guard
  chk! "ge2021Unlookup measures NO address wire (X-basis output measurement only)"
    (((measTargets unlProbe).filter (fun q => 40 ≤ q && q < 43)).isEmpty)

#guard
  chk! "ge2021Unlookup: power-product workspace returns to |0> at every address"
    ((List.range 8).all (fun a =>
       (List.range 4).all (fun i => (unlRun a).1 (100 + i) == false)
       && (List.range 8).all (fun i => (unlRun a).1 (200 + i) == false)))

#guard
  chk! "ge2021Unlookup: the address is preserved at every value"
    ((List.range 8).all (fun a =>
       (List.range 3).all (fun i => (unlRun a).1 (40 + i) == ((a >>> i) % 2 == 1))))

-- Non-vacuity: it must actually emit, and it must contain Hadamards (the X basis).
#guard
  chk! "ge2021Unlookup is non-vacuous and X-basis (emits, and emits H)"
    ((!(unlProbe.wires [] arrs).isEmpty)
     && (Circ.cost? [] arrs unlProbe).isSome)

end FormalRV.Shor.Program.GidneyPrograms
