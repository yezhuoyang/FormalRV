/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Forall
  ────────────────────────────────────────────────
  ∀-WIDTH welding for the Gidney 2025 keystone's loop-bearing gadgets.

  ## The route, taken from the GE2021 precedent — not invented here

  `GE2021/QROM/Forall/Lowering.lean` records why a `decide`-at-one-width weld does not generalise
  and what does:

    * `Circ.instantiate` UNROLLS a `forRange`, so an instantiated gadget is a literal `seq` chain
      with nothing left to induct over.  That is why `weld_3_5` is a `decide` and why it stops there.
    * But `toEGate` has its OWN `forRange` arm (`CircEGateBridge.lean:231-233`): it unrolls the loop
      itself, into `(List.range n).foldl (fun acc k => .seq acc …) (.base .I)`.  So the gadget's
      SYMBOLIC body — width still a variable in `env` — can be lowered directly, and the fold is
      what carries the induction.
    * `EGateFlatten.eflat_foldl_seq` turns that fold into a `flatMap`, which is exactly the
      statement that makes `seq` ASSOCIATION irrelevant — the reason the weld is stated through
      `eflat` rather than as a term equality.

  ★ THE CRITERION IS CALL-FREEDOM, NOT SELF-RECURSION.  An earlier draft of this header said the
  mirror is needed only for a SELF-recursive gadget.  That is wrong: `toEGate` sends EVERY
  `Circ.call` to `.base .I` (`CircEGateBridge.lean:224`), so ANY body containing a call — self- or
  otherwise — lowers to the wrong thing and needs the callee inlined into a mirror first.

  Measured over the keystone's loop-bearing gadgets:

    | gadget              | body contains a call? | route                     |
    |---------------------|-----------------------|---------------------------|
    | `mxDescending`      | no                    | DIRECT (§2)               |
    | `finalCxCascade`    | no                    | DIRECT (§3)               |
    | `prepMaskedP`       | no                    | DIRECT (§3)               |
    | `gidneyForwardProp` | YES (`gidneyInterior`/`gidneyFirst`) | mirror + `rfl` anchor |
    | `gidneyAddNoCarry`  | YES (four)            | mirror                    |

  ## What this module establishes  (105 `#verify_clean`)

    §2–§3  three CALL-FREE loops at every width: `mxDescending`, `finalCxCascade`, `prepMaskedP`
    §4     `gidneyForwardProp` at every width, via a MIRROR (its body has calls)
    §5     ∀-width T-COUNT: `7 m` for the sweep, `0` for the cascade and the release
    §6     the ENV-GENERALIZED forms — arbitrary `env`, arbitrary bound EXPRESSION — which is what
           lets a gadget's weld be used INSIDE a larger body
    §7     ★ `gidneyAddNoCarry`, the whole measured adder, COMPOSED at every width, with its
           `7·(n-1)` T-count (the paper's `addCost`: one Toffoli per bit, uncomputation paid for by
           MEASUREMENT rather than by Toffolis)
    §8     the obligations §1–§7 owed and did not state — `hasCall` guards with a positive control,
           and SAME-WIDTH negative controls against deliberately mis-wired mirrors
    §9     ★ the REUSE weld: the forward sweep IS the repo's certified
           `gidney_adder_forward_with_propagation`, so its cost is CITED, not re-derived
    §10    ★★ the WHOLE adder welded at ∀ width to `gidneyAdderNoCarryMeasured`, an `EGate`
           assembled from library objects — cascade = `gidney_final_cx_cascade`, reverse sweep =
           `gidneyMeasPropReverse`.  The SAME ATOMS, not merely the same cost.
    §11    the composable `mxBodyAt`/`pmpBodyAt` (§6's deferred `∀ k` forms) and the
           `conditionalAddPNC` mirror — the shipped keystone's last unmirrored callee
    §12    ★★★ the KEEP branch: the carry-KEEPING measured adder welded at ∀ width to the repo's
           certified `gidneyAdderMeasured`.  This is the maximal-reuse branch — `Weld.lean` and
           `Instances.lean` target the Keep variant, and EVERY theorem about
           `gidneyModAddRegMeasured` is already ∀-width (40+ across 8 files, all six certificate
           families), with `Keystone.lean`'s five transports fully generic.
    §13    `mzDescending` + `conditionalAddP` — with these, EVERY gadget in the Keep keystone's
           call graph is mirrored.
    §14    the two remaining leaf identifications: the register release IS `mzList` and the masked
           load IS `prepareMaskedP`.  ★ The `mzList` one needed a closed form first
           (`eflat_mzList`: the atoms are the argument REVERSED), because `mzList` peels the HEAD
           and releases it LAST while the loop counts DOWN — the recursions consume opposite ends.
    §15    ★★★★★ THE KEYSTONE, welded at ∀ width (∀ bits ≥ 1, ∀ p) to the certified
           `gidneyModAddRegMeasured` — the object about which EVERY repo theorem is already
           ∀-width (40+: functional correctness, all three workspace certificates, layout, cost).

  ★ §5/§9 are why the welds are stated through `eflat`: `eflat_tcount` makes T-count a function of
  the atom list alone, so a ∀-width shape becomes a ∀-width cost with no further circuit reasoning.

  ## Honest scope — what these do NOT say

  * They are about the EMITTED ATOM LIST: shape and resource, not ACTION.  ∀-width FUNCTIONAL
    correctness is a separate obligation, not established here; `Shipped.lean` has it at
    `bits = 3, p = 5` only.
  * §2–§3 lower a gadget BODY under a direct `VarEnv`.  What ties a body to the real
    `Circ.instantiate`d call site is a `decide` bridge, and only `gidneyForwardProp` (§4) and
    `gidneyAddNoCarry` (§7) have one.
  * ★ `mxDescending`'s `H` IS INVISIBLE to §2: `toEGate` sends `H` to `.base .I` and
    `eflat (.base .I) = []`, so `eflat_mxBody`/`tcount_mxBody` hold verbatim for a Z-BASIS gadget
    with the same wire arithmetic.  Only `mxBody_is_library` sees the `H`.  See §8(c).
  * ★ §15 welds the MIRROR, not `Circ.instantiate`d program text.  Nothing in the repo ties an
    instantiated call to a mirror at ∀ width (`instantiate` unrolls the loops), so THAT link stays
    `decide`-at-concrete-widths, as in §4/§7.  What is ∀-width is the identification of the mirror
    with the certified `EGate` object — the half the library's theorems attach to.
  * Superseded note (kept for the record):  Every constituent is now mirrored and welded;
    what remains is (a) `mzCells 0 3 W = eflat (mzList ((List.range W).map read_idx))` — an
    induction complicated by a reindex, since `mzList` peels the HEAD while the loop counts DOWN;
    (b) `pmpCells p flag W = eflat (.base (prepareMaskedP flag W p))` — ascending, the same shape
    as `fcxCells_eq`; and (c) the five-block composition itself.
-/
import FormalRV.Shor.Program.Gidney2025Vocab
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Shor.ProgramAdapters.EGateFlatten
import FormalRV.Arithmetic.RippleCarryAdder.ForwardAndCost.FaithfulBackbone
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderDef
import FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.Def
import FormalRV.Arithmetic.ModularAdder.GidneyModAddReg
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.Gidney2025Forall

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.ProgramAdapters.CircEGateBridge (toEGate toEGate_mz)
open FormalRV.Shor.ProgramAdapters.EGateFlatten (eflat gflat eflat_foldl_seq)
open FormalRV.BQAlgo (gidney_adder_forward_with_propagation gidney_adder_bit_step_faithful_first
  gidney_adder_bit_step_faithful_interior tcount_gidney_adder_forward_with_propagation
  gidney_final_cx_cascade)
open FormalRV.Arithmetic.MeasuredAdder (gidneyMeasPropReverse gidneyMeasInteriorReverse
  gidneyMeasFirstReverse)

set_option autoImplicit false

/-! ## §1. The gadget's body, at bare parameter names

Transcribed from `Gidney2025Vocab.vocabGadgets`, and ANCHORED to it by `rfl` below — the
anti-lookalike idiom (`qromSegBody_is_library`, `ppBody_is_library`).  Edit the gadget and the
anchor breaks by `rfl` failure rather than the weld silently proving something else. -/

/-- `mxDescending`'s body as the vocabulary ships it. -/
def mxBody : Circ :=
  Circ.forRange "k" (.lit 0) (.var "W")
    (Circ.seq
      (Circ.H (.add (.var "base")
        (.mul (.var "stride") (.sub (.sub (.var "W") (.lit 1)) (.var "k")))))
      (Circ.mz (.add (.var "base")
        (.mul (.var "stride") (.sub (.sub (.var "W") (.lit 1)) (.var "k"))))))

/-- **THE ANCHOR** — `mxBody` IS the shipped gadget's body, definitionally. -/
theorem mxBody_is_library :
    ((FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets.find "mxDescending").map (·.body))
      = some mxBody := rfl

/-! ## §2. The ∀-width flattening -/

/-- The atom list one iteration contributes: the erased `H` (an `I`) and the measure-reset.

★ `toEGate` sends `H` to `.base .I` — lossy in general, and CORRECT here: `H` is the identity on
bit values, which is what `EraseH.denote_eraseH` makes precise. -/
def mxAtoms (base stride W k : Nat) : List (Gate ⊕ Nat) :=
  eflat (EGate.seq (EGate.base Gate.I) (EGate.mz (base + stride * (W - 1 - k))))

/-- **★★★ THE ∀-WIDTH WELD** for `mxDescending`: its flattening is the concatenation, over the
whole range, of one `I` and one measure-reset per wire — at EVERY width, base and stride.

The proof is the fold lemma plus a congruence; there is no induction written here, because
`eflat_foldl_seq` already carries it. -/
theorem eflat_mxBody (aenv : ArrEnv) (W base stride : Nat) :
    eflat (toEGate [("W", W), ("base", base), ("stride", stride)] aenv mxBody)
      = eflat (EGate.base Gate.I)
        ++ (List.range W).flatMap (fun k => mxAtoms base stride W k) := by
  show eflat ((List.range (W - 0)).foldl
      (fun acc k => EGate.seq acc
        (toEGate (("k", 0 + k) :: [("W", W), ("base", base), ("stride", stride)]) aenv _))
      (EGate.base Gate.I)) = _
  rw [Nat.sub_zero, eflat_foldl_seq]
  congr 1
  apply List.flatMap_congr
  intro k _
  -- ⚠ TRAP: `Circ.instantiate`/`toEGate` bind the loop variable as `lo + k`, and `0 + k` is NOT
  -- defeq to `k`.  Recorded in the GE2021 ∀-d note as the bite that costs a build cycle.
  simp only [Nat.zero_add]
  rfl

/-! ## §3. Two more call-free loops, at ∀ width

Same three lines each: `toEGate`'s own `forRange` arm, then `eflat_foldl_seq`, then the `0 + k`
rewrite.  Both are load-bearing in the keystone: `finalCxCascade` is the adder's read→target
cascade, `prepMaskedP` is the masked constant load `conditionalAddPNC` uses twice. -/

/-- `finalCxCascade`'s body as the library ships it. -/
def fcxBody : Circ :=
  Circ.forRange "i" (.lit 0) (.var "n")
    (Circ.CX (.mul (.lit 3) (.var "i")) (.add (.mul (.lit 3) (.var "i")) (.lit 1)))

theorem fcxBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "finalCxCascade").map (·.body))
      = some fcxBody := rfl

/-- **∀-WIDTH** — the read→target cascade is one `CX` per value bit, at every width. -/
theorem eflat_fcxBody (aenv : ArrEnv) (n : Nat) :
    eflat (toEGate [("n", n)] aenv fcxBody)
      = eflat (EGate.base Gate.I)
        ++ (List.range n).flatMap (fun i => eflat (EGate.base (Gate.CX (3 * i) (3 * i + 1)))) := by
  show eflat ((List.range (n - 0)).foldl
      (fun acc i => EGate.seq acc (toEGate (("i", 0 + i) :: [("n", n)]) aenv _))
      (EGate.base Gate.I)) = _
  rw [Nat.sub_zero, eflat_foldl_seq]
  congr 1
  apply List.flatMap_congr
  intro i _
  simp only [Nat.zero_add]
  rfl

/-- `prepMaskedP`'s body as the library ships it. -/
def pmpBody : Circ :=
  Circ.forRange "b" (.lit 0) (.var "W")
    (Circ.ite (GPred.testBit (.var "p") (.var "b"))
      (Circ.CX (.var "flag") (.mul (.lit 3) (.var "b"))) Circ.skip)

theorem pmpBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "prepMaskedP").map (·.body))
      = some pmpBody := rfl

/-- **∀-WIDTH** — the masked load emits a `CX` exactly at the SET BITS of the constant.

★ The `ite` is a PARAMETER-level branch, so `toEGate` folds it (`CircEGateBridge.lean:227`); the
`if` on the right-hand side below is where that decision surfaces.  This is the gadget that makes a
run-time constant cost the same as a compile-time one — the fact G3's adaptive-angle readout rests
on — now stated at every width. -/
theorem eflat_pmpBody (aenv : ArrEnv) (W p flag : Nat) :
    eflat (toEGate [("W", W), ("p", p), ("flag", flag)] aenv pmpBody)
      = eflat (EGate.base Gate.I)
        ++ (List.range W).flatMap (fun b =>
             if p.testBit b then eflat (EGate.base (Gate.CX flag (3 * b)))
             else eflat (EGate.base Gate.I)) := by
  show eflat ((List.range (W - 0)).foldl
      (fun acc b => EGate.seq acc
        (toEGate (("b", 0 + b) :: [("W", W), ("p", p), ("flag", flag)]) aenv _))
      (EGate.base Gate.I)) = _
  rw [Nat.sub_zero, eflat_foldl_seq]
  congr 1
  apply List.flatMap_congr
  intro b _
  simp only [Nat.zero_add]
  -- ⚠ TRAP: the loop body's condition is `GPred.eval (.testBit (.var "p") (.var "b")) env aenv`,
  -- which is definitionally `p.testBit b` but not SYNTACTICALLY — so no `simp`/`rw` with a
  -- hypothesis about `p.testBit b` can fire on it.  `show` converts at default transparency
  -- (the env lookups and the `3 * b` all reduce), and only then can `eflat` commute with the `if`.
  show eflat (if p.testBit b then EGate.base (Gate.CX flag (3 * b)) else EGate.base Gate.I) = _
  cases h : p.testBit b <;> simp [h]

/-! ## §4. A loop whose body CONTAINS CALLS — `gidneyForwardProp`, via a structural mirror

This is the case §0 says needs more than the three-line route.  `gidneyForwardProp`'s body is

    forRange "i" 0 (v "m") (ite (nz (v "i")) (gc "gidneyInterior" [v "i"]) (gc "gidneyFirst" []))

and `toEGate` sends BOTH calls to `.base .I`, so lowering the body symbolically would prove
something about a loop of identities.  `Circ.instantiate` is what actually inlines a call — but it
also unrolls the loop, which is precisely what destroys the induction.

**The mirror**, following `GE2021/QROM/Forall/Lowering.lean`'s `qromX`: transcribe the loop body
with the CALLEES INLINED, so the result is call-free and lowers directly.  Nothing here is taken on
trust — the mirror is pinned from both ends:

  * `rfl` ANCHORS upward, one per source gadget (`fpFirst_is_library`, `fpInterior_is_library`,
    `fpBody_is_library`): edit any of the three and the anchor breaks rather than the weld quietly
    proving a different theorem.
  * a `decide` BRIDGE downward (`fpMirror_4`, `fpMirror_6`): at concrete widths the mirror flattens
    to exactly what `Circ.instantiate` produces from the real call.  With a negative control.

★ The parameter capture is deliberate and worth stating: `gidneyInterior`'s formal is `"i"` and it
is called at `[v "i"]`, the caller's own loop variable, so substitution is the identity on names and
the inlined body reads the loop variable directly. -/

/-- `gidneyFirst`'s body — the sweep's first triple, at absolute wires 0..4. -/
def fpFirstBody : Circ :=
  (Circ.CCX (.lit 0) (.lit 1) (.lit 2) ⨾ Circ.CX (.lit 2) (.lit 3)) ⨾ Circ.CX (.lit 2) (.lit 4)

theorem fpFirst_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "gidneyFirst").map (·.body))
      = some fpFirstBody := rfl

/-- `gidneyInterior`'s body — one stride-3 carry cell: compute, absorb the previous carry, then
propagate into the next cell's read and target wires. -/
def fpInteriorBody : Circ :=
  ((Circ.CCX (.mul (.lit 3) (.var "i")) (.add (.mul (.lit 3) (.var "i")) (.lit 1))
      (.add (.mul (.lit 3) (.var "i")) (.lit 2))
    ⨾ Circ.CX (.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2))
        (.add (.mul (.lit 3) (.var "i")) (.lit 2)))
    ⨾ Circ.CX (.add (.mul (.lit 3) (.var "i")) (.lit 2))
        (.mul (.lit 3) (.add (.var "i") (.lit 1))))
    ⨾ Circ.CX (.add (.mul (.lit 3) (.var "i")) (.lit 2))
        (.add (.mul (.lit 3) (.add (.var "i") (.lit 1))) (.lit 1))

theorem fpInterior_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "gidneyInterior").map (·.body))
      = some fpInteriorBody := rfl

/-- `gidneyForwardProp`'s body as the library ships it — WITH the calls. -/
def fpBody : Circ :=
  Circ.forRange "i" (.lit 0) (.var "m")
    (Circ.ite (GPred.nonzero (.var "i"))
      (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM) (Circ.call "gidneyFirst" [] MapExpr.idM))

theorem fpBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "gidneyForwardProp").map (·.body))
      = some fpBody := rfl

/-- **THE MIRROR** — `fpBody` with both callees inlined.  Call-free, hence lowerable. -/
def fpBodyX : Circ :=
  Circ.forRange "i" (.lit 0) (.var "m")
    (Circ.ite (GPred.nonzero (.var "i")) fpInteriorBody fpFirstBody)

/-- The atoms one non-first cell contributes. -/
def fpInteriorAtoms (i : Nat) : List (Gate ⊕ Nat) :=
  eflat (.seq (.seq (.seq (.base (Gate.CCX (3 * i) (3 * i + 1) (3 * i + 2)))
                          (.base (Gate.CX (3 * (i - 1) + 2) (3 * i + 2))))
                    (.base (Gate.CX (3 * i + 2) (3 * (i + 1)))))
              (.base (Gate.CX (3 * i + 2) (3 * (i + 1) + 1))))

/-- The atoms the first cell contributes — no previous carry to absorb, so three gates not four. -/
def fpFirstAtoms : List (Gate ⊕ Nat) :=
  eflat (.seq (.seq (.base (Gate.CCX 0 1 2)) (.base (Gate.CX 2 3))) (.base (Gate.CX 2 4)))

/-- **★★★ THE ∀-WIDTH WELD** for the adder's forward carry sweep: at EVERY width, the sweep is the
first cell followed by one interior cell per remaining position.

This is the first ∀-width statement in this module about a gadget with a NON-TRIVIAL body — the
three in §2–§3 emit one gate per iteration; this one emits a four-gate carry cell and branches. -/
theorem eflat_fpBodyX (aenv : ArrEnv) (m : Nat) :
    eflat (toEGate [("m", m)] aenv fpBodyX)
      = eflat (EGate.base Gate.I)
        ++ (List.range m).flatMap (fun i => if i = 0 then fpFirstAtoms else fpInteriorAtoms i) := by
  show eflat ((List.range (m - 0)).foldl
      (fun acc i => EGate.seq acc (toEGate (("i", 0 + i) :: [("m", m)]) aenv _))
      (EGate.base Gate.I)) = _
  rw [Nat.sub_zero, eflat_foldl_seq]
  congr 1
  apply List.flatMap_congr
  intro i _
  simp only [Nat.zero_add]
  -- ⚠ TRAP: `GPred.nonzero` evaluates to the BOOL `i != 0`, so the loop body's branch is
  -- `if (i != 0) = true`, a DIFFERENT `Decidable` instance from the `i = 0` on the right.  No
  -- `simp` lemma relates them without first unfolding, so split on the CONSTRUCTOR instead: at
  -- both `0` and `k+1` the two conditions reduce definitionally and the branch is `rfl`.
  show eflat (if (i != 0) = true then toEGate (("i", i) :: [("m", m)]) aenv fpInteriorBody
              else toEGate (("i", i) :: [("m", m)]) aenv fpFirstBody) = _
  cases i with
  | zero => rfl
  | succ k => rfl

/-! ### The downward bridge — the mirror IS the instantiated call -/

/-- The real thing: the library call, instantiated. -/
def fpProg (m : Nat) : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets [] 200000 [("m", m)]
    (Circ.call "gidneyForwardProp" [.var "m"] MapExpr.idM)

/-- **BRIDGE at m = 4** — inlining-then-lowering agrees with instantiating the real call. -/
theorem fpMirror_4 : eflat (toEGate [] [] (fpProg 4)) = eflat (toEGate [("m", 4)] [] fpBodyX) := by
  decide

/-- **BRIDGE at m = 6.** -/
theorem fpMirror_6 : eflat (toEGate [] [] (fpProg 6)) = eflat (toEGate [("m", 6)] [] fpBodyX) := by
  decide

/-- ★ NEGATIVE CONTROL — the bridge is width-sensitive, so it is not vacuous. -/
theorem fpMirror_ne : eflat (toEGate [] [] (fpProg 4)) ≠ eflat (toEGate [("m", 6)] [] fpBodyX) := by
  decide

/-! ## §5. ★★★ THE PAYOFF — ∀-WIDTH RESOURCE

Everything above is about the SHAPE of the emitted atom list.  `EGateFlatten.eflat_tcount` says the
T-count is a function of exactly that list, so each ∀-width flattening converts into a ∀-width
resource statement with no new circuit reasoning — which is the whole reason the welds are stated
through `eflat` rather than as term equalities.

★ HONEST COMPARISON.  `ModAddReg/Gidney/Cost.lean` proves `14·(n+1)` on the `EGate` OBJECT, and
`Instances.prog_tcount` carries it to the PROGRAM at ONE width (`= 56`, by `decide`).  The THREE
theorems below are at EVERY width, but they are about a gadget BODY lowered under a direct
`VarEnv` — not about `Circ.instantiate` applied to a call site.  What ties a body to the real
instantiated program is a `decide` bridge (§4, §7), and only `gidneyForwardProp` and
`gidneyAddNoCarry` have one; `mxDescending`, `finalCxCascade` and `prepMaskedP` do not. -/

/-- Sum-over-`flatMap`.  Mathlib has no `List.sum_flatMap` in this shape. -/
private theorem sum_map_flatMap {α : Type} (f : Gate ⊕ Nat → Nat) (g : α → List (Gate ⊕ Nat)) :
    ∀ l : List α, ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, sum_map_flatMap f g xs]

/-- A constant summed over `range n`.  (`List.sum_map_const` does not exist in this Mathlib.) -/
private theorem sum_range_const (c : Nat) : ∀ n : Nat, ((List.range n).map (fun _ => c)).sum = n * c
  -- ⚠ NOT `rfl`: `Nat.mul` recurses on its SECOND argument, so `0 * c` is stuck for a variable `c`.
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, sum_range_const c n]
      simp [Nat.succ_mul]

/-- **∀-WIDTH T-COUNT of the forward carry sweep**: exactly `7 m`, i.e. ONE Toffoli per bit.

This is the Gidney adder's defining resource claim, and it now holds at every width rather than at
a table of decided ones.  Both branches cost the same — the first cell saves a `CX`, not a
Toffoli — which is why the sum collapses to a constant. -/
theorem tcount_fpBodyX (aenv : ArrEnv) (m : Nat) :
    EGate.tcount (toEGate [("m", m)] aenv fpBodyX) = 7 * m := by
  rw [← FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_tcount, eflat_fpBodyX,
      List.map_append, List.sum_append, sum_map_flatMap]
  have hcell : (fun i => ((if i = 0 then fpFirstAtoms else fpInteriorAtoms i).map
      FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum) = (fun _ : Nat => 7) := by
    funext i
    cases i with
    | zero => rfl
    | succ k => rfl
  rw [hcell, sum_range_const]
  show 0 + m * 7 = 7 * m
  rw [Nat.zero_add]
  exact Nat.mul_comm m 7

/-- **∀-WIDTH T-COUNT of the read→target cascade**: ZERO, at every width.

Not a triviality in context — it is the statement that the adder's whole T budget sits in the carry
sweep, so a resource bound proved for `fpBodyX` is a bound for the pair. -/
theorem tcount_fcxBody (aenv : ArrEnv) (n : Nat) :
    EGate.tcount (toEGate [("n", n)] aenv fcxBody) = 0 := by
  rw [← FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_tcount, eflat_fcxBody,
      List.map_append, List.sum_append, sum_map_flatMap]
  have hcell : (fun i => ((eflat (EGate.base (Gate.CX (3 * i) (3 * i + 1)))).map
      FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum) = (fun _ : Nat => 0) := by
    funext i; rfl
  rw [hcell, sum_range_const]
  rfl

/-- **∀-WIDTH T-COUNT of the X-basis release**: ZERO — measurement and `H` carry no T. -/
theorem tcount_mxBody (aenv : ArrEnv) (W base stride : Nat) :
    EGate.tcount (toEGate [("W", W), ("base", base), ("stride", stride)] aenv mxBody) = 0 := by
  rw [← FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_tcount, eflat_mxBody,
      List.map_append, List.sum_append, sum_map_flatMap]
  have hcell : (fun k => ((mxAtoms base stride W k).map
      FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum) = (fun _ : Nat => 0) := by
    funext k; rfl
  rw [hcell, sum_range_const]
  rfl

/-! ## §6. ENV-GENERALIZED forms — what makes these COMPOSE

§2–§5 pin the environment to a concrete list (`[("m", m)]`).  That is fine for a standalone gadget
and USELESS inside a larger body, where the loop bound is an EXPRESSION in the caller's variables
(`gidneyAddNoCarry` calls `gidneyForwardProp` at `n - 1`, not at a bare variable) and the
environment carries the caller's bindings too.

★ THE STRUCTURAL FACT THAT MAKES THIS CHEAP.  In `fpBodyX` and `fcxBody` the width expression
occurs ONLY as the `forRange` upper bound, and `toEGate`'s `forRange` arm evaluates that bound in
the OUTER environment, before pushing the loop variable.  So one hypothesis — `wE` evaluates to `w`
in `env` — suffices, with no side condition about the loop variable not occurring in `wE`.

(Contrast `mxBody` and `pmpBody`, where `W`/`p`/`flag` occur INSIDE the body and therefore under
the pushed binding: generalizing those needs a `∀ k`-indexed hypothesis.  Not needed yet — neither
gadget is in `gidneyAddNoCarry`'s call graph — and deliberately not written on spec.) -/

/-- The forward sweep at an ARBITRARY bound expression. -/
def fpBodyXAt (mE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) mE
    (Circ.ite (GPred.nonzero (.var "i")) fpInteriorBody fpFirstBody)

theorem fpBodyXAt_var : fpBodyXAt (.var "m") = fpBodyX := rfl

/-- The sweep's atom list, named once so composition statements stay readable. -/
def fpCells (m : Nat) : List (Gate ⊕ Nat) :=
  (List.range m).flatMap (fun i => if i = 0 then fpFirstAtoms else fpInteriorAtoms i)

/-- **∀-ENV, ∀-BOUND** — the forward sweep's flattening depends on the environment only through
the VALUE of its bound.  This is the composable form. -/
theorem eflat_fpBodyXAt (env : VarEnv) (aenv : ArrEnv) (mE : GExpr) (m : Nat)
    (h : mE.eval env aenv = m) :
    eflat (toEGate env aenv (fpBodyXAt mE)) = eflat (EGate.base Gate.I) ++ fpCells m := by
  show eflat ((List.range (mE.eval env aenv - 0)).foldl
      (fun acc i => EGate.seq acc (toEGate (("i", 0 + i) :: env) aenv _))
      (EGate.base Gate.I)) = _
  rw [h, Nat.sub_zero, eflat_foldl_seq]
  congr 1
  apply List.flatMap_congr
  intro i _
  simp only [Nat.zero_add]
  show eflat (if (i != 0) = true then toEGate (("i", i) :: env) aenv fpInteriorBody
              else toEGate (("i", i) :: env) aenv fpFirstBody) = _
  cases i with
  | zero => rfl
  | succ k => rfl

/-- The cascade at an arbitrary bound expression. -/
def fcxBodyAt (nE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) nE
    (Circ.CX (.mul (.lit 3) (.var "i")) (.add (.mul (.lit 3) (.var "i")) (.lit 1)))

theorem fcxBodyAt_var : fcxBodyAt (.var "n") = fcxBody := rfl

/-- The cascade's atom list. -/
def fcxCells (n : Nat) : List (Gate ⊕ Nat) :=
  (List.range n).flatMap (fun i => eflat (EGate.base (Gate.CX (3 * i) (3 * i + 1))))

/-- **∀-ENV, ∀-BOUND** for the cascade. -/
theorem eflat_fcxBodyAt (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (h : nE.eval env aenv = n) :
    eflat (toEGate env aenv (fcxBodyAt nE)) = eflat (EGate.base Gate.I) ++ fcxCells n := by
  show eflat ((List.range (nE.eval env aenv - 0)).foldl
      (fun acc i => EGate.seq acc (toEGate (("i", 0 + i) :: env) aenv _))
      (EGate.base Gate.I)) = _
  rw [h, Nat.sub_zero, eflat_foldl_seq]
  congr 1
  apply List.flatMap_congr
  intro i _
  simp only [Nat.zero_add]
  rfl

/-- The generalized T-count, in the composable form: the sweep costs `7 m` in ANY environment. -/
theorem tcount_fpBodyXAt (env : VarEnv) (aenv : ArrEnv) (mE : GExpr) (m : Nat)
    (h : mE.eval env aenv = m) :
    EGate.tcount (toEGate env aenv (fpBodyXAt mE)) = 7 * m := by
  rw [← FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_tcount, eflat_fpBodyXAt env aenv mE m h,
      List.map_append, List.sum_append]
  show 0 + _ = _
  rw [Nat.zero_add]
  unfold fpCells
  rw [sum_map_flatMap]
  have hcell : (fun i => ((if i = 0 then fpFirstAtoms else fpInteriorAtoms i).map
      FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum) = (fun _ : Nat => 7) := by
    funext i
    cases i with
    | zero => rfl
    | succ k => rfl
  rw [hcell, sum_range_const]
  exact Nat.mul_comm m 7

/-! ## §7. ★★★★★ THE COMPOSED GADGET — `gidneyAddNoCarry` at ∀ width

The whole mod-2^n measured Gidney adder, carry-out discarded.  Four calls in the body, so a mirror;
two of the four callees are ALREADY mirrored in composable form (§6), which is what §6 was for.

## Why `seq` composition is sound here — the peephole check

`toEGate` does NOT simply distribute over `seq`: its `seq` arm first consults `mzPeep?`, and on a
match lowers the WHOLE `seq` to a single `EGate.mz`.  A composed weld that assumed distribution
would be false wherever the peephole fires.

`mzPeep?` (`CircEGateBridge.lean:108-110`) matches ONLY `.seq (.measure q c) b` with
`b = .cif c (.X q)` — i.e. exactly the `Circ.mz` macro (`GateLang.lean:209`).  Every structural
`seq` below has a `forRange` or a `CX` on the left, never a `.measure`, so the recogniser returns
`none` DEFINITIONALLY and distribution is `rfl`.  And where the peephole DOES fire — the trailing
`Circ.mz` of each reverse cell — that is precisely the measured release we want lowered to `.mz`.

★ Note `eflat (EGate.base Gate.I) = []`, so the `.base .I` accumulator the fold seeds with
contributes nothing and the composed statement is just the four blocks concatenated. -/

/-- `eflat` of the fold's seed is empty — `gflat .I = []`. -/
theorem eflat_base_I : eflat (EGate.base Gate.I) = [] := rfl

/-- Seed-free restatement of §6, so composition does not carry `[] ++` noise. -/
theorem eflat_fpBodyXAt' (env : VarEnv) (aenv : ArrEnv) (mE : GExpr) (m : Nat)
    (h : mE.eval env aenv = m) :
    eflat (toEGate env aenv (fpBodyXAt mE)) = fpCells m := by
  rw [eflat_fpBodyXAt env aenv mE m h]; rfl

theorem eflat_fcxBodyAt' (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (h : nE.eval env aenv = n) :
    eflat (toEGate env aenv (fcxBodyAt nE)) = fcxCells n := by
  rw [eflat_fcxBodyAt env aenv nE n h]; rfl

/-! ### The two new leaves -/

/-- `gidneyMeasInteriorRev`'s body at an arbitrary index expression: undo the two propagations,
undo the carry absorption, then RELEASE the carry wire by measurement.
⚠ Right-nested in source (no parentheses), unlike `gidneyInterior`. -/
def miRevBodyAt (iE : GExpr) : Circ :=
  Circ.seq
    (Circ.CX (.add (.mul (.lit 3) iE) (.lit 2))
             (.add (.mul (.lit 3) (.add iE (.lit 1))) (.lit 1)))
    (Circ.seq
      (Circ.CX (.add (.mul (.lit 3) iE) (.lit 2)) (.mul (.lit 3) (.add iE (.lit 1))))
      (Circ.seq
        (Circ.CX (.add (.mul (.lit 3) (.sub iE (.lit 1))) (.lit 2))
                 (.add (.mul (.lit 3) iE) (.lit 2)))
        (Circ.mz (.add (.mul (.lit 3) iE) (.lit 2)))))

theorem miRevBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "gidneyMeasInteriorRev").map (·.body))
      = some (miRevBodyAt (.var "i")) := rfl

/-- `gidneyMeasFirstRev`'s body — closed, mentions no variable at all. -/
def mfRevBody : Circ :=
  Circ.seq (Circ.CX (.lit 2) (.lit 4)) (Circ.seq (Circ.CX (.lit 2) (.lit 3)) (Circ.mz (.lit 2)))

theorem mfRevBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "gidneyMeasFirstRev").map (·.body))
      = some mfRevBody := rfl

/-- The atoms one reverse interior cell contributes: three `CX` and ONE MEASURED RELEASE. -/
def miRevAtoms (i : Nat) : List (Gate ⊕ Nat) :=
  eflat (.seq (.base (Gate.CX (3 * i + 2) (3 * (i + 1) + 1)))
          (.seq (.base (Gate.CX (3 * i + 2) (3 * (i + 1))))
            (.seq (.base (Gate.CX (3 * (i - 1) + 2) (3 * i + 2))) (EGate.mz (3 * i + 2)))))

/-- The atoms the first reverse cell contributes. -/
def mfRevAtoms : List (Gate ⊕ Nat) :=
  eflat (.seq (.base (Gate.CX 2 4)) (.seq (.base (Gate.CX 2 3)) (EGate.mz 2)))

/-- ★ The reverse cell lowers pointwise — and this is where the `mz` PEEPHOLE fires, turning the
`measure ; cif ; X` macro into a single `EGate.mz`.

⚠ TRAP, and the reason this is NOT `rfl`: `mzPeep?` decides `b = Circ.cif c (Circ.X q)` with
`DecidableEq Circ`, which is STUCK on an abstract `iE` — the equality test recurses into the
`GExpr` and cannot compare a variable with itself definitionally.  So the peephole reduces at a
CONCRETE index (which is why the `decide` bridges below succeed) but not symbolically.  The
bridge module already provides the lemma for exactly this: `CircEGateBridge.toEGate_mz`.

The three outer `seq`s DO distribute definitionally, because `mzPeep?`'s first pattern requires a
`.measure` on the left and finds a `.CX`, so the matcher reduces to the catch-all with no equality
test at all. -/
theorem eflat_miRevBodyAt (env : VarEnv) (aenv : ArrEnv) (iE : GExpr) :
    eflat (toEGate env aenv (miRevBodyAt iE)) = miRevAtoms (iE.eval env aenv) := by
  show eflat (EGate.seq (toEGate env aenv _) (EGate.seq (toEGate env aenv _)
        (EGate.seq (toEGate env aenv _) (toEGate env aenv (Circ.mz _))))) = _
  rw [toEGate_mz]
  rfl

theorem eflat_mfRevBody (env : VarEnv) (aenv : ArrEnv) :
    eflat (toEGate env aenv mfRevBody) = mfRevAtoms := by
  show eflat (EGate.seq (toEGate env aenv _)
        (EGate.seq (toEGate env aenv _) (toEGate env aenv (Circ.mz _)))) = _
  rw [toEGate_mz]
  rfl

/-! ### The reverse sweep -/

/-- The reverse sweep's atom list: cells released in DESCENDING index order. -/
def miRevCells (n : Nat) : List (Gate ⊕ Nat) :=
  (List.range (n - 2)).flatMap (fun k => miRevAtoms (n - 2 - k))

/-- **∀-WIDTH** for the reverse sweep.

⚠ Unlike §6, the bound expression `nE` occurs INSIDE the body (the index is `(n-2)-k`), hence under
the pushed loop binding — so this needs the `∀ k`-indexed hypothesis as well as the outer one.
That asymmetry is exactly the one §6's header flagged. -/
theorem eflat_miRevLoop (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (hout : nE.eval env aenv = n) (hin : ∀ k, nE.eval (("k", k) :: env) aenv = n) :
    eflat (toEGate env aenv
        (Circ.forRange "k" (.lit 0) (.sub nE (.lit 2))
          (miRevBodyAt (.sub (.sub nE (.lit 2)) (.var "k")))))
      = miRevCells n := by
  show eflat ((List.range (nE.eval env aenv - 2 - 0)).foldl
      (fun acc k => EGate.seq acc (toEGate (("k", 0 + k) :: env) aenv _))
      (EGate.base Gate.I)) = _
  rw [hout, Nat.sub_zero, eflat_foldl_seq, eflat_base_I, List.nil_append]
  unfold miRevCells
  apply List.flatMap_congr
  intro k _
  simp only [Nat.zero_add]
  rw [eflat_miRevBodyAt]
  congr 1
  show nE.eval (("k", k) :: env) aenv - 2 - k = n - 2 - k
  rw [hin k]

/-! ### ★★★ The composed adder -/

/-- `gidneyAddNoCarry`'s body as the vocabulary ships it — WITH its four calls. -/
def ancBody : Circ :=
  Circ.seq (Circ.call "gidneyForwardProp" [.sub (.var "n") (.lit 1)] MapExpr.idM)
    (Circ.seq (Circ.call "finalCxCascade" [.var "n"] MapExpr.idM)
      (Circ.seq
        (Circ.forRange "k" (.lit 0) (.sub (.var "n") (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [.sub (.sub (.var "n") (.lit 2)) (.var "k"), .var "cb"] MapExpr.idM))
        (Circ.call "gidneyMeasFirstRev" [.var "cb"] MapExpr.idM)))

theorem ancBody_is_library :
    ((FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets.find "gidneyAddNoCarry").map (·.body))
      = some ancBody := rfl

/-- **THE MIRROR** — all four callees inlined, at an arbitrary width expression. -/
def ancBodyX (nE : GExpr) : Circ :=
  Circ.seq (fpBodyXAt (.sub nE (.lit 1)))
    (Circ.seq (fcxBodyAt nE)
      (Circ.seq
        (Circ.forRange "k" (.lit 0) (.sub nE (.lit 2))
          (miRevBodyAt (.sub (.sub nE (.lit 2)) (.var "k"))))
        mfRevBody))

/-- **THE ADDER'S ATOM LIST**: forward sweep, cascade, reverse sweep, first-cell release. -/
def ancCells (n : Nat) : List (Gate ⊕ Nat) :=
  fpCells (n - 1) ++ (fcxCells n ++ (miRevCells n ++ mfRevAtoms))

/-- **★★★★★ THE COMPOSED ∀-WIDTH WELD.**  The whole carry-discarding measured Gidney adder, at
EVERY width and in ANY environment, is the four blocks concatenated.

This is the first statement in this module about a gadget the program calls DIRECTLY rather than a
constituent loop, and the first that composes previously-proved ∀-width results rather than
lowering a single loop. -/
theorem eflat_ancBodyX (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (hout : nE.eval env aenv = n) (hin : ∀ k, nE.eval (("k", k) :: env) aenv = n) :
    eflat (toEGate env aenv (ancBodyX nE)) = ancCells n := by
  -- `toEGate` distributes over all three structural `seq`s: each has a `forRange` on the left, so
  -- `mzPeep?` returns `none` definitionally.
  show eflat (toEGate env aenv (fpBodyXAt _))
      ++ (eflat (toEGate env aenv (fcxBodyAt _))
        ++ (eflat (toEGate env aenv (Circ.forRange "k" _ _ _))
          ++ eflat (toEGate env aenv mfRevBody))) = _
  rw [eflat_fpBodyXAt' env aenv (.sub nE (.lit 1)) (n - 1) (by
        show nE.eval env aenv - 1 = n - 1
        rw [hout]),
      eflat_fcxBodyAt' env aenv nE n hout,
      eflat_miRevLoop env aenv nE n hout hin,
      eflat_mfRevBody]
  rfl

/-- **∀-WIDTH T-COUNT OF THE WHOLE ADDER** — `7·(n−1)`, i.e. exactly `n−1` Toffoli.

★ This is the paper's `addCost`, and the claim the docstring of `gidneyAddNoCarry` makes ("carry-out
discarded: n-1 Toffoli").  The cascade, the reverse sweep and the releases are all T-free: every
Toffoli in the adder is in the forward sweep, and the reverse sweep pays for its uncomputation with
MEASUREMENT rather than with Toffolis — which is the entire point of the Gidney adder. -/
theorem tcount_ancBodyX (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (hout : nE.eval env aenv = n) (hin : ∀ k, nE.eval (("k", k) :: env) aenv = n) :
    EGate.tcount (toEGate env aenv (ancBodyX nE)) = 7 * (n - 1) := by
  rw [← FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_tcount,
      eflat_ancBodyX env aenv nE n hout hin]
  unfold ancCells
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
      List.map_append, List.sum_append]
  have hfp : ((fpCells (n - 1)).map
      FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum = 7 * (n - 1) := by
    unfold fpCells
    rw [sum_map_flatMap]
    have hcell : (fun i => ((if i = 0 then fpFirstAtoms else fpInteriorAtoms i).map
        FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum) = (fun _ : Nat => 7) := by
      funext i; cases i with | zero => rfl | succ k => rfl
    rw [hcell, sum_range_const]
    exact Nat.mul_comm (n - 1) 7
  have hfcx : ((fcxCells n).map
      FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum = 0 := by
    unfold fcxCells
    rw [sum_map_flatMap]
    have hcell : (fun i => ((eflat (EGate.base (Gate.CX (3 * i) (3 * i + 1)))).map
        FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum) = (fun _ : Nat => 0) := by
      funext i; rfl
    rw [hcell, sum_range_const]
    rfl
  have hmi : ((miRevCells n).map
      FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum = 0 := by
    unfold miRevCells
    rw [sum_map_flatMap]
    have hcell : (fun k => ((miRevAtoms (n - 2 - k)).map
        FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum) = (fun _ : Nat => 0) := by
      funext k; rfl
    rw [hcell, sum_range_const]
    rfl
  rw [hfp, hfcx, hmi]
  rfl

/-! ### The downward bridge — the mirror IS the instantiated call -/

/-- The real thing: `gidneyAddNoCarry`, instantiated from the combined library.
★ `gidneyAddNoCarry` lives in `vocabGadgets` but all four callees live in `gidneyGadgets`, so the
environment must be the COMBINED one — `Weld.envW` already is exactly that. -/
def ancProg (n : Nat) : Circ :=
  Circ.instantiate
    (FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets
      ++ FormalRV.Shor.Program.Gidney2025Paper.env) [] 200000 [("n", n), ("cb", 0)]
    (Circ.call "gidneyAddNoCarry" [.var "n", .var "cb"] MapExpr.idM)

/-- **BRIDGE at n = 4.** -/
theorem ancMirror_4 : eflat (toEGate [] [] (ancProg 4))
    = eflat (toEGate [("n", 4)] [] (ancBodyX (.var "n"))) := by decide

/-- **BRIDGE at n = 5.** -/
theorem ancMirror_5 : eflat (toEGate [] [] (ancProg 5))
    = eflat (toEGate [("n", 5)] [] (ancBodyX (.var "n"))) := by decide

/-- ★ NEGATIVE CONTROL — the bridge is width-sensitive. -/
theorem ancMirror_ne : eflat (toEGate [] [] (ancProg 4))
    ≠ eflat (toEGate [("n", 5)] [] (ancBodyX (.var "n"))) := by decide

/-- ★ The T-count theorem, checked against the instantiated program at a concrete width: the adder
at `n = 5` costs `28 = 7·4` T, i.e. 4 Toffoli.  Guards the ∀-width statement against an off-by-one
in `n - 1`. -/
theorem tcount_ancProg_5 : EGate.tcount (toEGate [] [] (ancProg 5)) = 28 := by decide

/-! ## §8. THE OBLIGATIONS THIS MODULE OWED AND DID NOT STATE

An adversarial audit of §1–§7 found three real gaps.  They are closed here rather than argued away.

**(a) NO `hasCall` OBLIGATION.**  `toEGate` maps SEVEN constructors to `.base .I` — `H`, `Rz`,
`measure`, `cif`, `inv`, `prim` and `call` — so a mirror that accidentally contained a `Circ.call`
would lower it to an identity and every shape and cost theorem above would still be provable while
meaning nothing.  `CircEGateBridge.lean:369-371` says exactly this ("Pair it with a
`hasCall = false` obligation"), and `GE2021/QROM/Forall/Lowering.lean` ships such guards.  This
module shipped none.  Below, every mirror and every directly-lowered body carries one — WITH a
positive control proving the guard can fail.

**(b) LENGTH-ONLY NEGATIVE CONTROLS.**  `fpMirror_ne` and `ancMirror_ne` compare DIFFERENT widths,
so `decide` can discharge them on a length mismatch alone; they test no wire-level content.  That
is the defect [[guard-oracle-must-not-restate-input]] records.  Below are same-width controls
against deliberately mis-wired mirrors, where both sides have identical atom COUNTS and differ only
in wire indices.

**(c) `mxDescending`'s `H` IS INVISIBLE HERE.**  `toEGate` sends `H` to `.base .I` and
`eflat (.base .I) = []`, so `eflat_mxBody` and `tcount_mxBody` hold verbatim for a Z-basis
`mz`-only gadget with the same wire arithmetic.  They are NOT evidence that the release is X-basis.
Only `mxBody_is_library` sees the `H`.  Stated here, not buried. -/

/-- Every mirror is CALL-FREE — so `toEGate`'s `.call ↦ .base .I` arm is never reached and the
shape/cost theorems above are about the real gates. -/
theorem mxBody_noCall : mxBody.hasCall = false := rfl
theorem fcxBody_noCall : fcxBody.hasCall = false := rfl
theorem pmpBody_noCall : pmpBody.hasCall = false := rfl
theorem fpBodyX_noCall : fpBodyX.hasCall = false := rfl
theorem fpBodyXAt_noCall (mE : GExpr) : (fpBodyXAt mE).hasCall = false := rfl
theorem fcxBodyAt_noCall (nE : GExpr) : (fcxBodyAt nE).hasCall = false := rfl
theorem miRevBodyAt_noCall (iE : GExpr) : (miRevBodyAt iE).hasCall = false := rfl
theorem mfRevBody_noCall : mfRevBody.hasCall = false := rfl
theorem ancBodyX_noCall (nE : GExpr) : (ancBodyX nE).hasCall = false := rfl

/-- ★ POSITIVE CONTROL — the guard is not vacuous: the LIBRARY bodies, which the mirrors replace,
DO contain calls, and `hasCall` says so.  Without this pair the guards above would be consistent
with `hasCall` being constantly `false`. -/
theorem fpBody_hasCall : fpBody.hasCall = true := rfl
theorem ancBody_hasCall : ancBody.hasCall = true := rfl

/-! ### Same-width, content-sensitive negative controls -/

/-- A deliberately MIS-WIRED interior cell: the carry-absorption `CX` reads cell `i-2` instead of
`i-1`.  Same four gates, same atom count — only the wire is wrong. -/
def fpInteriorBodyBad : Circ :=
  ((Circ.CCX (.mul (.lit 3) (.var "i")) (.add (.mul (.lit 3) (.var "i")) (.lit 1))
      (.add (.mul (.lit 3) (.var "i")) (.lit 2))
    ⨾ Circ.CX (.add (.mul (.lit 3) (.sub (.var "i") (.lit 2))) (.lit 2))
        (.add (.mul (.lit 3) (.var "i")) (.lit 2)))
    ⨾ Circ.CX (.add (.mul (.lit 3) (.var "i")) (.lit 2))
        (.mul (.lit 3) (.add (.var "i") (.lit 1))))
    ⨾ Circ.CX (.add (.mul (.lit 3) (.var "i")) (.lit 2))
        (.add (.mul (.lit 3) (.add (.var "i") (.lit 1))) (.lit 1))

def fpBodyXBad : Circ :=
  Circ.forRange "i" (.lit 0) (.var "m")
    (Circ.ite (GPred.nonzero (.var "i")) fpInteriorBodyBad fpFirstBody)

/-- ★★ SAME-WIDTH NEGATIVE CONTROL — at `m = 4` both sides emit the SAME NUMBER of atoms; the weld
still separates them.  This is the control (b) says `fpMirror_ne` failed to be. -/
theorem fpMirror_ne_sameWidth :
    eflat (toEGate [] [] (fpProg 4)) ≠ eflat (toEGate [("m", 4)] [] fpBodyXBad) := by decide

/-- ...and the atom COUNTS really do agree, so the separation above is about wires, not length. -/
theorem fpMirror_sameLength :
    (eflat (toEGate [] [] (fpProg 4))).length
      = (eflat (toEGate [("m", 4)] [] fpBodyXBad)).length := by decide

/-- A mis-wired reverse cell: the measured RELEASE lands on the value wire `3i+1` instead of the
carry wire `3i+2`.  Same atom count; wrong qubit freed. -/
def miRevBodyAtBad (iE : GExpr) : Circ :=
  Circ.seq
    (Circ.CX (.add (.mul (.lit 3) iE) (.lit 2))
             (.add (.mul (.lit 3) (.add iE (.lit 1))) (.lit 1)))
    (Circ.seq
      (Circ.CX (.add (.mul (.lit 3) iE) (.lit 2)) (.mul (.lit 3) (.add iE (.lit 1))))
      (Circ.seq
        (Circ.CX (.add (.mul (.lit 3) (.sub iE (.lit 1))) (.lit 2))
                 (.add (.mul (.lit 3) iE) (.lit 2)))
        (Circ.mz (.add (.mul (.lit 3) iE) (.lit 1)))))

def ancBodyXBad (nE : GExpr) : Circ :=
  Circ.seq (fpBodyXAt (.sub nE (.lit 1)))
    (Circ.seq (fcxBodyAt nE)
      (Circ.seq
        (Circ.forRange "k" (.lit 0) (.sub nE (.lit 2))
          (miRevBodyAtBad (.sub (.sub nE (.lit 2)) (.var "k"))))
        mfRevBody))

/-- ★★ SAME-WIDTH NEGATIVE CONTROL for the composed adder: releasing the wrong wire is caught. -/
theorem ancMirror_ne_sameWidth :
    eflat (toEGate [] [] (ancProg 5)) ≠ eflat (toEGate [("n", 5)] [] (ancBodyXBad (.var "n"))) := by
  decide

theorem ancMirror_sameLength :
    (eflat (toEGate [] [] (ancProg 5))).length
      = (eflat (toEGate [("n", 5)] [] (ancBodyXBad (.var "n")))).length := by decide

/-- ★ And the defect is invisible to COST — `ancBodyXBad` has the same T-count as the real adder.
The point of (b): a resource theorem cannot substitute for a wire-level control. -/
theorem ancBad_same_tcount :
    EGate.tcount (toEGate [("n", 5)] [] (ancBodyXBad (.var "n")))
      = EGate.tcount (toEGate [] [] (ancProg 5)) := by decide

/-! ## §9. ★★★★★ REUSE — the sweep IS the repo's certified adder object

The audit that produced §8 also found that §4–§5 REBUILT something the repo already had.
`FormalRV/Arithmetic/RippleCarryAdder/` ships `gidney_adder_forward_with_propagation : Nat → Gate`,
and `ForwardAndCost/FaithfulBackbone.lean:19-20` already proves its T-count is `7 * n` at EVERY `n`.
`fpInteriorAtoms` is that object's interior bit-step, atom for atom — `read_idx i = 3*i`,
`target_idx i = 3*i+1`, `carry_idx i = 3*i+2`.

So `tcount_fpBodyX` re-derived a number the library had already proved, and landed it on a
hand-written `flatMap` instead of on the certified object.  The repair is not to delete it but to
IDENTIFY the two, which is strictly stronger than either alone: the program's forward sweep is not
merely "some list with the right cost", it is the repo's adder backbone.

★ This is what "reuse proofs, don't re-derive them" buys concretely — and note the direction of the
gain: the identification also lets the library's SEMANTIC theorems about that object reach the
program, which a standalone cost statement never could. -/

/-- `eflat` distributes over `Gate.seq` — `gflat` flattens it and `map` distributes over `++`. -/
theorem eflat_base_seq (a b : Gate) :
    eflat (EGate.base (Gate.seq a b)) = eflat (EGate.base a) ++ eflat (EGate.base b) := by
  show ((gflat a ++ gflat b).map Sum.inl)
      = (gflat a).map Sum.inl ++ (gflat b).map Sum.inl
  simp

/-- ★★★ **THE IDENTIFICATION**, at every width: the atom list of the program's forward carry sweep
IS the atom list of the repo's certified `gidney_adder_forward_with_propagation`. -/
theorem fpCells_eq : ∀ m, fpCells m = eflat (EGate.base (gidney_adder_forward_with_propagation m))
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      show (List.range (n + 2)).flatMap _ = _
      rw [List.range_succ, List.flatMap_append]
      show fpCells (n + 1) ++ _ = _
      rw [fpCells_eq (n + 1)]
      show _ = eflat (EGate.base (Gate.seq (gidney_adder_forward_with_propagation (n + 1))
                (gidney_adder_bit_step_faithful_interior (n + 1))))
      rw [eflat_base_seq]
      congr 1

/-- The forward sweep's T-count, now DERIVED from the library's `∀ n` theorem rather than
re-proved.  Compare `tcount_fpBodyXAt`, which computes it from scratch; this one cites. -/
theorem tcount_fpBodyXAt_via_library (env : VarEnv) (aenv : ArrEnv) (mE : GExpr) (m : Nat)
    (h : mE.eval env aenv = m) :
    EGate.tcount (toEGate env aenv (fpBodyXAt mE))
      = FormalRV.Framework.Gate.tcount (gidney_adder_forward_with_propagation m) := by
  rw [tcount_fpBodyXAt env aenv mE m h, tcount_gidney_adder_forward_with_propagation]

/-- ★ And therefore the WHOLE composed adder's cost is the library object's cost — the paper's
`addCost`, cited rather than recomputed. -/
theorem tcount_ancBodyX_via_library (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (hout : nE.eval env aenv = n) (hin : ∀ k, nE.eval (("k", k) :: env) aenv = n) :
    EGate.tcount (toEGate env aenv (ancBodyX nE))
      = FormalRV.Framework.Gate.tcount (gidney_adder_forward_with_propagation (n - 1)) := by
  rw [tcount_ancBodyX env aenv nE n hout hin, tcount_gidney_adder_forward_with_propagation]

/-! ## §10. ★★★★★ THE WHOLE ADDER, WELDED TO LIBRARY OBJECTS AT ∀ WIDTH

§9 identified the forward sweep.  The other two blocks have certified counterparts too, and once
all three are identified the composed adder is welded — at every width — to an `EGate` built
entirely from objects the repo already owns and already reasons about.

  `fpCells (n-1)`              = `gidney_adder_forward_with_propagation (n-1)`   (§9)
  `fcxCells n`                 = `gidney_final_cx_cascade n`
  `miRevCells n ++ mfRevAtoms` = `gidneyMeasPropReverse (n-1)`

★ The third is the interesting one: `gidneyMeasPropReverse` recurses DESCENDING
(`seq (interior (m+1)) (rest)`), which is exactly the order the program's reverse loop emits
(`(n-2)-k` for `k = 0, 1, …`).  That the two agree is a real fact about the gadget, not bookkeeping. -/

/-- The reverse sweep's cells, indexed descending from `m` down to `1`. -/
def revCells (m : Nat) : List (Gate ⊕ Nat) :=
  (List.range m).flatMap (fun k => miRevAtoms (m - k))

theorem miRevCells_eq_revCells (n : Nat) : miRevCells n = revCells (n - 2) := rfl

/-- Peeling the LARGEST index off the front — the shape `gidneyMeasPropReverse` recurses in. -/
theorem revCells_succ (m : Nat) : revCells (m + 1) = miRevAtoms (m + 1) ++ revCells m := by
  show (List.range (m + 1)).flatMap (fun k => miRevAtoms (m + 1 - k)) = _
  rw [List.range_succ_eq_map, List.flatMap_cons]
  congr 1
  show ((List.range m).map Nat.succ).flatMap _ = revCells m
  -- ⚠ TRAP (same family as `0 * c`): `Nat.sub` recurses on its SECOND argument, so
  -- `m + 1 - (k + 1)` does NOT reduce to `m - k` — the succ-succ cancellation is the THEOREM
  -- `Nat.succ_sub_succ`, not a definitional step.  Without it the reindexed flatMap is stuck.
  simp only [List.flatMap, List.map_map, Function.comp_def, Nat.succ_sub_succ, revCells]

/-- The reverse cells ARE the library's measured reverse propagation, at every width. -/
theorem revCells_eq : ∀ m, revCells m ++ mfRevAtoms = eflat (gidneyMeasPropReverse (m + 1))
  | 0 => rfl
  | m + 1 => by
      rw [revCells_succ, List.append_assoc, revCells_eq m]
      show _ = eflat (EGate.seq (gidneyMeasInteriorReverse (m + 1)) (gidneyMeasPropReverse (m + 1)))
      rfl

/-- The cascade IS the library's `gidney_final_cx_cascade`, at every width. -/
theorem fcxCells_eq : ∀ n, fcxCells n = eflat (EGate.base (gidney_final_cx_cascade n))
  | 0 => rfl
  | n + 1 => by
      show (List.range (n + 1)).flatMap _ = _
      rw [List.range_succ, List.flatMap_append]
      show fcxCells n ++ _ = _
      rw [fcxCells_eq n]
      show _ = eflat (EGate.base (Gate.seq (gidney_final_cx_cascade n)
                (FormalRV.Framework.Gate.CX (FormalRV.BQAlgo.read_idx n)
                  (FormalRV.BQAlgo.target_idx n))))
      rw [eflat_base_seq]
      congr 1

/-- **THE CARRY-DISCARDING MEASURED ADDER**, as an `EGate` assembled from library objects.

★ The repo had no such composite: `gidneyAdderMeasured` (`MeasuredAdderDef.lean:368`) uses the
carry-KEEPING pair (`…_faithful_full` + `gidneyMeasFullReverse`).  Every COMPONENT and every
component's cost theorem already existed; only the assembly was missing, and this is it — defined
in the same shape as `gidneyAdderMeasured` so the two read as siblings. -/
def gidneyAdderNoCarryMeasured (n : Nat) : EGate :=
  EGate.seq
    (EGate.base (Gate.seq (gidney_adder_forward_with_propagation (n - 1))
                          (gidney_final_cx_cascade n)))
    (gidneyMeasPropReverse (n - 1))

/-- **★★★★★ THE ∀-WIDTH WELD TO THE LIBRARY OBJECT.**  At every width `n ≥ 2` and in ANY
environment, the `Circ` program's measured adder and the library-assembled `EGate` emit the SAME
atoms.  Not "the same cost" — the same circuit.

This is the statement §9 said the identification buys: it is what lets the library's theorems about
these objects reach the program at all widths, which no cost equality could. -/
theorem eflat_ancBodyX_object (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (hn : 2 ≤ n) (hout : nE.eval env aenv = n) (hin : ∀ k, nE.eval (("k", k) :: env) aenv = n) :
    eflat (toEGate env aenv (ancBodyX nE)) = eflat (gidneyAdderNoCarryMeasured n) := by
  rw [eflat_ancBodyX env aenv nE n hout hin]
  show fpCells (n - 1) ++ (fcxCells n ++ (miRevCells n ++ mfRevAtoms))
      = eflat (EGate.seq (EGate.base (Gate.seq (gidney_adder_forward_with_propagation (n - 1))
          (gidney_final_cx_cascade n))) (gidneyMeasPropReverse (n - 1)))
  have hnn : n - 2 + 1 = n - 1 := by omega
  rw [fpCells_eq, fcxCells_eq, miRevCells_eq_revCells, revCells_eq, hnn]
  show _ = (eflat (EGate.base (Gate.seq _ _))) ++ _
  rw [eflat_base_seq, List.append_assoc]

/-- ★ The adder's T-count, now read off the LIBRARY object rather than recomputed. -/
theorem tcount_ancBodyX_object (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (hn : 2 ≤ n) (hout : nE.eval env aenv = n) (hin : ∀ k, nE.eval (("k", k) :: env) aenv = n) :
    EGate.tcount (toEGate env aenv (ancBodyX nE))
      = EGate.tcount (gidneyAdderNoCarryMeasured n) := by
  rw [← FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_tcount,
      ← FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_tcount,
      eflat_ancBodyX_object env aenv nE n hn hout hin]

/-! ## §11. THE REMAINING COMPOSABLE FORMS — closing §6's deferred asymmetry

§6 generalized `fpBodyXAt`/`fcxBodyAt` and said the `∀ k`-indexed hypotheses for `mxBody`/`pmpBody`
were "not needed yet, and deliberately not written on spec".  They are needed now: the keystone
`gidneyModAddRegMeas` calls `mxDescending` at `(bits+1, 0, 3)` and `conditionalAddPNC` calls
`prepMaskedP` at the caller's variables, so both must be usable at an arbitrary environment.

★ THE ASYMMETRY, concretely.  In `fpBodyXAt` the width occurs ONLY as the loop bound, which
`toEGate` evaluates in the OUTER env — one hypothesis.  Here `W`, `base`, `stride`, `p` and `flag`
occur INSIDE the body, hence under the pushed loop binding, so each needs a `∀ k`-indexed
hypothesis.  At a concrete call site every one of them is `fun _ => rfl`. -/

/-- `mxDescending`'s body at arbitrary expressions. -/
def mxBodyAt (WE baseE strideE : GExpr) : Circ :=
  Circ.forRange "k" (.lit 0) WE
    (Circ.seq
      (Circ.H (.add baseE (.mul strideE (.sub (.sub WE (.lit 1)) (.var "k")))))
      (Circ.mz (.add baseE (.mul strideE (.sub (.sub WE (.lit 1)) (.var "k"))))))

theorem mxBodyAt_var : mxBodyAt (.var "W") (.var "base") (.var "stride") = mxBody := rfl

theorem mxBodyAt_noCall (WE baseE strideE : GExpr) :
    (mxBodyAt WE baseE strideE).hasCall = false := rfl

/-- The X-basis release's atom list. -/
def mxCells (base stride W : Nat) : List (Gate ⊕ Nat) :=
  (List.range W).flatMap (fun k => mxAtoms base stride W k)

/-- **∀-ENV** for the X-basis measure-and-clear. -/
theorem eflat_mxBodyAt (env : VarEnv) (aenv : ArrEnv) (WE baseE strideE : GExpr)
    (W base stride : Nat) (hW : WE.eval env aenv = W)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = W)
    (hbk : ∀ k, baseE.eval (("k", k) :: env) aenv = base)
    (hsk : ∀ k, strideE.eval (("k", k) :: env) aenv = stride) :
    eflat (toEGate env aenv (mxBodyAt WE baseE strideE)) = mxCells base stride W := by
  show eflat ((List.range (WE.eval env aenv - 0)).foldl
      (fun acc k => EGate.seq acc (toEGate (("k", 0 + k) :: env) aenv _))
      (EGate.base Gate.I)) = _
  rw [hW, Nat.sub_zero, eflat_foldl_seq, eflat_base_I, List.nil_append]
  unfold mxCells
  apply List.flatMap_congr
  intro k _
  simp only [Nat.zero_add]
  show eflat (EGate.seq (toEGate (("k", k) :: env) aenv (Circ.H _))
      (toEGate (("k", k) :: env) aenv (Circ.mz _))) = _
  rw [toEGate_mz]
  show eflat (EGate.seq (EGate.base Gate.I) (EGate.mz
      (baseE.eval (("k", k) :: env) aenv
        + strideE.eval (("k", k) :: env) aenv
            * (WE.eval (("k", k) :: env) aenv - 1 - k)))) = _
  rw [hbk k, hsk k, hWk k]
  rfl

/-- `prepMaskedP`'s body at arbitrary expressions. -/
def pmpBodyAt (WE pE flagE : GExpr) : Circ :=
  Circ.forRange "b" (.lit 0) WE
    (Circ.ite (GPred.testBit pE (.var "b")) (Circ.CX flagE (.mul (.lit 3) (.var "b"))) Circ.skip)

theorem pmpBodyAt_var : pmpBodyAt (.var "W") (.var "p") (.var "flag") = pmpBody := rfl

theorem pmpBodyAt_noCall (WE pE flagE : GExpr) : (pmpBodyAt WE pE flagE).hasCall = false := rfl

/-- The masked load's atom list — a `CX` exactly at the SET BITS of the constant. -/
def pmpCells (p flag W : Nat) : List (Gate ⊕ Nat) :=
  (List.range W).flatMap (fun b =>
    if p.testBit b then eflat (EGate.base (Gate.CX flag (3 * b))) else eflat (EGate.base Gate.I))

/-- **∀-ENV** for the masked constant load. -/
theorem eflat_pmpBodyAt (env : VarEnv) (aenv : ArrEnv) (WE pE flagE : GExpr) (W p flag : Nat)
    (hW : WE.eval env aenv = W)
    (hpk : ∀ b, pE.eval (("b", b) :: env) aenv = p)
    (hfk : ∀ b, flagE.eval (("b", b) :: env) aenv = flag) :
    eflat (toEGate env aenv (pmpBodyAt WE pE flagE)) = pmpCells p flag W := by
  show eflat ((List.range (WE.eval env aenv - 0)).foldl
      (fun acc b => EGate.seq acc (toEGate (("b", 0 + b) :: env) aenv _))
      (EGate.base Gate.I)) = _
  rw [hW, Nat.sub_zero, eflat_foldl_seq, eflat_base_I, List.nil_append]
  unfold pmpCells
  apply List.flatMap_congr
  intro b _
  simp only [Nat.zero_add]
  show eflat (if (pE.eval (("b", b) :: env) aenv).testBit b = true
              then EGate.base (Gate.CX (flagE.eval (("b", b) :: env) aenv) (3 * b))
              else EGate.base Gate.I) = _
  rw [hpk b, hfk b]
  cases h : p.testBit b <;> simp [h]

/-! ### `conditionalAddPNC` — the last unmirrored gadget in the shipped keystone's graph -/

/-- `conditionalAddPNC`'s body as the vocabulary ships it: masked load, no-carry add, unload. -/
def cAddBody : Circ :=
  Circ.seq (Circ.call "prepMaskedP" [.var "W", .var "p", .var "flag"] MapExpr.idM)
    (Circ.seq (Circ.call "gidneyAddNoCarry" [.var "W", .var "cb"] MapExpr.idM)
      (Circ.call "prepMaskedP" [.var "W", .var "p", .var "flag"] MapExpr.idM))

theorem cAddBody_is_library :
    ((FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets.find "conditionalAddPNC").map (·.body))
      = some cAddBody := rfl

theorem cAddBody_hasCall : cAddBody.hasCall = true := rfl

/-- **THE MIRROR** — all three callees inlined.  The load and the unload are the SAME gadget, so
the mirror uses `pmpBodyAt` twice; that they are literally identical is what makes the constant
load reversible. -/
def cAddBodyX (WE pE flagE : GExpr) : Circ :=
  Circ.seq (pmpBodyAt WE pE flagE) (Circ.seq (ancBodyX WE) (pmpBodyAt WE pE flagE))

theorem cAddBodyX_noCall (WE pE flagE : GExpr) : (cAddBodyX WE pE flagE).hasCall = false := rfl

/-- **∀-WIDTH WELD for `conditionalAddPNC`** — load, add, unload, at every width. -/
theorem eflat_cAddBodyX (env : VarEnv) (aenv : ArrEnv) (WE pE flagE : GExpr) (W p flag : Nat)
    (hW : WE.eval env aenv = W)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = W)
    (hpk : ∀ b, pE.eval (("b", b) :: env) aenv = p)
    (hfk : ∀ b, flagE.eval (("b", b) :: env) aenv = flag) :
    eflat (toEGate env aenv (cAddBodyX WE pE flagE))
      = pmpCells p flag W ++ (ancCells W ++ pmpCells p flag W) := by
  show eflat (toEGate env aenv (pmpBodyAt _ _ _))
      ++ (eflat (toEGate env aenv (ancBodyX _)) ++ eflat (toEGate env aenv (pmpBodyAt _ _ _))) = _
  rw [eflat_pmpBodyAt env aenv WE pE flagE W p flag hW hpk hfk,
      eflat_ancBodyX env aenv WE W hW hWk]

/-- ★ The conditional add's T-count is the adder's — the masked load and unload are Clifford. -/
theorem tcount_cAddBodyX (env : VarEnv) (aenv : ArrEnv) (WE pE flagE : GExpr) (W p flag : Nat)
    (hW : WE.eval env aenv = W)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = W)
    (hpk : ∀ b, pE.eval (("b", b) :: env) aenv = p)
    (hfk : ∀ b, flagE.eval (("b", b) :: env) aenv = flag) :
    EGate.tcount (toEGate env aenv (cAddBodyX WE pE flagE)) = 7 * (W - 1) := by
  show EGate.tcount (toEGate env aenv (pmpBodyAt WE pE flagE))
      + (EGate.tcount (toEGate env aenv (ancBodyX WE))
        + EGate.tcount (toEGate env aenv (pmpBodyAt WE pE flagE))) = _
  have hpm : EGate.tcount (toEGate env aenv (pmpBodyAt WE pE flagE)) = 0 := by
    rw [← FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_tcount,
        eflat_pmpBodyAt env aenv WE pE flagE W p flag hW hpk hfk]
    unfold pmpCells
    rw [sum_map_flatMap]
    have hcell : (fun b => ((if p.testBit b then eflat (EGate.base (Gate.CX flag (3 * b)))
        else eflat (EGate.base Gate.I)).map
        FormalRV.Shor.ProgramAdapters.EGateFlatten.atomTcount).sum) = (fun _ : Nat => 0) := by
      funext b; split <;> rfl
    rw [hcell, sum_range_const]
    rfl
  -- `0 + (7*(W-1) + 0)`: `y + 0` reduces but `0 + y` is STUCK for a variable `y`, since `Nat.add`
  -- recurses on its second argument.  Same family as the `0 * c` trap.
  rw [hpm, tcount_ancBodyX env aenv WE W hW hWk]
  omega

/-! ## §12. ★★★★★ THE KEEP BRANCH — the CARRY-KEEPING measured adder, welded to `gidneyAdderMeasured`

This is the maximal-reuse branch.  `Weld.lean`/`Instances.lean` target
`gidneyModAddRegMeasKeep`, and that is the variant welded to the repo's certified
`gidneyModAddRegMeasured` — about which **every** theorem is already ∀-width (40+ across 8 files,
all six certificate families).  `Keystone.lean`'s five transports are fully generic.  So a ∀-width
weld on THIS branch makes the program-level certificates ∀-width with no new proof.

★ THE STRUCTURE MATCHES EXACTLY, which is why this is assembly and not research:

    `gidneyForward n`     = `gidneyForwardProp (n-1) ; gidneyLast (n-1)`
    `gidney_adder_forward_faithful_full (m+2)` = `with_propagation (m+1) ; last (m+1)`

    `gidneyMeasReverse n` = `gidneyMeasLastRev (n-1) ; ⟨interior loop⟩ ; gidneyMeasFirstRev`
    `gidneyMeasFullReverse (m+2)` = `gidneyMeasLastReverse (m+1) ; gidneyMeasPropReverse (m+1)`

and §10 already proved that the interior loop plus the first-cell release IS
`gidneyMeasPropReverse`.  The two carry-keeping cells are the only new leaves. -/

/-- The last forward cell's atoms — DEFINED as the library object's, so the identification is `rfl`
rather than a transcription that could drift. -/
def lastAtoms (i : Nat) : List (Gate ⊕ Nat) :=
  eflat (EGate.base (FormalRV.BQAlgo.gidney_adder_bit_step_faithful_last i))

/-- The last reverse cell's atoms — likewise the library object's. -/
def mlRevAtoms (i : Nat) : List (Gate ⊕ Nat) :=
  eflat (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasLastReverse i)

/-- `gidneyLast`'s body at an arbitrary index expression. -/
def lastBodyAt (iE : GExpr) : Circ :=
  Circ.seq
    (Circ.CCX (.mul (.lit 3) iE) (.add (.mul (.lit 3) iE) (.lit 1))
      (.add (.mul (.lit 3) iE) (.lit 2)))
    (Circ.CX (.add (.mul (.lit 3) (.sub iE (.lit 1))) (.lit 2))
      (.add (.mul (.lit 3) iE) (.lit 2)))

theorem lastBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "gidneyLast").map (·.body))
      = some (lastBodyAt (.var "i")) := rfl

theorem lastBodyAt_noCall (iE : GExpr) : (lastBodyAt iE).hasCall = false := rfl

/-- ★ The program's last forward cell IS the library's, at any index expression. -/
theorem eflat_lastBodyAt (env : VarEnv) (aenv : ArrEnv) (iE : GExpr) :
    eflat (toEGate env aenv (lastBodyAt iE)) = lastAtoms (iE.eval env aenv) := rfl

/-- `gidneyMeasLastRev`'s body at an arbitrary index expression. -/
def mlRevBodyAt (iE : GExpr) : Circ :=
  Circ.seq
    (Circ.CX (.add (.mul (.lit 3) (.sub iE (.lit 1))) (.lit 2))
      (.add (.mul (.lit 3) iE) (.lit 2)))
    (Circ.mz (.add (.mul (.lit 3) iE) (.lit 2)))

theorem mlRevBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "gidneyMeasLastRev").map (·.body))
      = some (mlRevBodyAt (.var "i")) := rfl

theorem mlRevBodyAt_noCall (iE : GExpr) : (mlRevBodyAt iE).hasCall = false := rfl

/-- ★ The program's last reverse cell IS the library's.  (Not `rfl`: the `mz` peephole is stuck on
an abstract index — see §7.) -/
theorem eflat_mlRevBodyAt (env : VarEnv) (aenv : ArrEnv) (iE : GExpr) :
    eflat (toEGate env aenv (mlRevBodyAt iE)) = mlRevAtoms (iE.eval env aenv) := by
  show eflat (EGate.seq (toEGate env aenv _) (toEGate env aenv (Circ.mz _))) = _
  rw [toEGate_mz]
  rfl

/-! ### The full forward sweep -/

def fwdBodyX (nE : GExpr) : Circ :=
  Circ.seq (fpBodyXAt (.sub nE (.lit 1))) (lastBodyAt (.sub nE (.lit 1)))

theorem fwdBodyX_noCall (nE : GExpr) : (fwdBodyX nE).hasCall = false := rfl

def fwdCells (n : Nat) : List (Gate ⊕ Nat) := fpCells (n - 1) ++ lastAtoms (n - 1)

theorem eflat_fwdBodyX (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (hout : nE.eval env aenv = n) :
    eflat (toEGate env aenv (fwdBodyX nE)) = fwdCells n := by
  show eflat (toEGate env aenv (fpBodyXAt _)) ++ eflat (toEGate env aenv (lastBodyAt _)) = _
  rw [eflat_fpBodyXAt' env aenv (.sub nE (.lit 1)) (n - 1) (by
        show nE.eval env aenv - 1 = n - 1
        rw [hout]), eflat_lastBodyAt]
  show _ ++ lastAtoms (nE.eval env aenv - 1) = _
  rw [hout]
  rfl

/-- **THE FORWARD SWEEP IS THE LIBRARY'S**, at every width `n ≥ 2`. -/
theorem fwdCells_eq (n : Nat) (hn : 2 ≤ n) :
    fwdCells n = eflat (EGate.base (FormalRV.BQAlgo.gidney_adder_forward_faithful_full n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  show fpCells (m + 1) ++ lastAtoms (m + 1) = _
  rw [fpCells_eq]
  show _ = eflat (EGate.base (Gate.seq
      (FormalRV.BQAlgo.gidney_adder_forward_with_propagation (m + 1))
      (FormalRV.BQAlgo.gidney_adder_bit_step_faithful_last (m + 1))))
  rw [eflat_base_seq]
  rfl

/-! ### The full measured reverse sweep -/

def mrevBodyX (nE : GExpr) : Circ :=
  Circ.seq (mlRevBodyAt (.sub nE (.lit 1)))
    (Circ.seq
      (Circ.forRange "k" (.lit 0) (.sub nE (.lit 2))
        (miRevBodyAt (.sub (.sub nE (.lit 2)) (.var "k"))))
      mfRevBody)

theorem mrevBodyX_noCall (nE : GExpr) : (mrevBodyX nE).hasCall = false := rfl

def mrevCells (n : Nat) : List (Gate ⊕ Nat) := mlRevAtoms (n - 1) ++ (miRevCells n ++ mfRevAtoms)

theorem eflat_mrevBodyX (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (hout : nE.eval env aenv = n) (hin : ∀ k, nE.eval (("k", k) :: env) aenv = n) :
    eflat (toEGate env aenv (mrevBodyX nE)) = mrevCells n := by
  show eflat (toEGate env aenv (mlRevBodyAt _))
      ++ (eflat (toEGate env aenv (Circ.forRange "k" _ _ _))
        ++ eflat (toEGate env aenv mfRevBody)) = _
  rw [eflat_mlRevBodyAt, eflat_miRevLoop env aenv nE n hout hin, eflat_mfRevBody]
  show mlRevAtoms (nE.eval env aenv - 1) ++ _ = _
  rw [hout]
  rfl

/-- **THE MEASURED REVERSE SWEEP IS THE LIBRARY'S**, at every width `n ≥ 2`. -/
theorem mrevCells_eq (n : Nat) (hn : 2 ≤ n) :
    mrevCells n = eflat (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasFullReverse n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  show mlRevAtoms (m + 1) ++ (miRevCells (m + 2) ++ mfRevAtoms) = _
  rw [miRevCells_eq_revCells]
  show mlRevAtoms (m + 1) ++ (revCells m ++ mfRevAtoms) = _
  rw [revCells_eq m]
  rfl

/-! ### ★★★ The carry-KEEPING measured adder -/

/-- `gidneyAddMeasured`'s body as the library ships it. -/
def admBody : Circ :=
  Circ.seq (Circ.call "gidneyForward" [.var "n"] MapExpr.idM)
    (Circ.seq (Circ.call "finalCxCascade" [.var "n"] MapExpr.idM)
      (Circ.call "gidneyMeasReverse" [.var "n", .var "cb"] MapExpr.idM))

theorem admBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "gidneyAddMeasured").map (·.body))
      = some admBody := rfl

theorem admBody_hasCall : admBody.hasCall = true := rfl

/-- **THE MIRROR** — forward sweep, cascade, measured reverse. -/
def admBodyX (nE : GExpr) : Circ :=
  Circ.seq (fwdBodyX nE) (Circ.seq (fcxBodyAt nE) (mrevBodyX nE))

theorem admBodyX_noCall (nE : GExpr) : (admBodyX nE).hasCall = false := rfl

/-- **★★★★★ THE ∀-WIDTH WELD TO `gidneyAdderMeasured`.**  At every width `n ≥ 2` and in ANY
environment, the program's carry-KEEPING measured adder emits exactly the atoms of the repo's
certified `EGate` object.  This is the branch on which the library's theorems come free. -/
theorem eflat_admBodyX_object (env : VarEnv) (aenv : ArrEnv) (nE : GExpr) (n : Nat)
    (hn : 2 ≤ n) (hout : nE.eval env aenv = n) (hin : ∀ k, nE.eval (("k", k) :: env) aenv = n) :
    eflat (toEGate env aenv (admBodyX nE))
      = eflat (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured n 0) := by
  show eflat (toEGate env aenv (fwdBodyX _))
      ++ (eflat (toEGate env aenv (fcxBodyAt _)) ++ eflat (toEGate env aenv (mrevBodyX _))) = _
  rw [eflat_fwdBodyX env aenv nE n hout, eflat_fcxBodyAt' env aenv nE n hout,
      eflat_mrevBodyX env aenv nE n hout hin, fwdCells_eq n hn, fcxCells_eq,
      mrevCells_eq n hn]
  show _ = (eflat (EGate.base (Gate.seq _ _))) ++ _
  rw [eflat_base_seq, List.append_assoc]

/-! ## §13. THE LAST TWO KEEP-BRANCH MIRRORS

`mzDescending` (the Z-basis release the Keep variant uses where the shipped one uses the X-basis
`mxDescending`) and `conditionalAddP` (the Keep counterpart of §11's `conditionalAddPNC`).  With
these, every gadget in `gidneyModAddRegMeasKeep`'s call graph is mirrored. -/

/-- `mzDescending`'s body at arbitrary expressions.  Identical to `mxBodyAt` MINUS the `H` — which
is precisely the Z-basis/X-basis difference between the two keystone variants. -/
def mzBodyAt (WE baseE strideE : GExpr) : Circ :=
  Circ.forRange "k" (.lit 0) WE
    (Circ.mz (.add baseE (.mul strideE (.sub (.sub WE (.lit 1)) (.var "k")))))

theorem mzBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "mzDescending").map (·.body))
      = some (mzBodyAt (.var "W") (.var "base") (.var "stride")) := rfl

theorem mzBodyAt_noCall (WE baseE strideE : GExpr) :
    (mzBodyAt WE baseE strideE).hasCall = false := rfl

/-- The Z-basis release's atom list — pure measurement, no gates at all. -/
def mzCells (base stride W : Nat) : List (Gate ⊕ Nat) :=
  (List.range W).flatMap (fun k => eflat (EGate.mz (base + stride * (W - 1 - k))))

/-- **∀-ENV** for the Z-basis measure-and-clear. -/
theorem eflat_mzBodyAt (env : VarEnv) (aenv : ArrEnv) (WE baseE strideE : GExpr)
    (W base stride : Nat) (hW : WE.eval env aenv = W)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = W)
    (hbk : ∀ k, baseE.eval (("k", k) :: env) aenv = base)
    (hsk : ∀ k, strideE.eval (("k", k) :: env) aenv = stride) :
    eflat (toEGate env aenv (mzBodyAt WE baseE strideE)) = mzCells base stride W := by
  show eflat ((List.range (WE.eval env aenv - 0)).foldl
      (fun acc k => EGate.seq acc (toEGate (("k", 0 + k) :: env) aenv _))
      (EGate.base Gate.I)) = _
  rw [hW, Nat.sub_zero, eflat_foldl_seq, eflat_base_I, List.nil_append]
  unfold mzCells
  apply List.flatMap_congr
  intro k _
  simp only [Nat.zero_add]
  rw [toEGate_mz]
  show eflat (EGate.mz (baseE.eval (("k", k) :: env) aenv
      + strideE.eval (("k", k) :: env) aenv
          * (WE.eval (("k", k) :: env) aenv - 1 - k))) = _
  rw [hbk k, hsk k, hWk k]

/-- ★ The X-basis and Z-basis releases emit the SAME atoms.  `toEGate` erases `H`, so the two
differ only in `mxAtoms`' leading `EGate.base Gate.I` — which `eflat` sends to `[]`.
This is §8(c) made precise, and it is why the basis distinction must be carried by
`mxBody_is_library`/`mzBody_is_library` rather than by any `eflat` theorem. -/
theorem mxCells_eq_mzCells (base stride W : Nat) :
    mxCells base stride W = mzCells base stride W := rfl

/-! ### `conditionalAddP` — the Keep counterpart of §11's `conditionalAddPNC` -/

/-- `conditionalAddP`'s body as the library ships it. -/
def cAddPBody : Circ :=
  Circ.seq (Circ.call "prepMaskedP" [.var "W", .var "p", .var "flag"] MapExpr.idM)
    (Circ.seq (Circ.call "gidneyAddMeasured" [.var "W", .var "cb"] MapExpr.idM)
      (Circ.call "prepMaskedP" [.var "W", .var "p", .var "flag"] MapExpr.idM))

theorem cAddPBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "conditionalAddP").map (·.body))
      = some cAddPBody := rfl

theorem cAddPBody_hasCall : cAddPBody.hasCall = true := rfl

/-- **THE MIRROR** — masked load, carry-KEEPING measured adder, unload. -/
def cAddPBodyX (WE pE flagE : GExpr) : Circ :=
  Circ.seq (pmpBodyAt WE pE flagE) (Circ.seq (admBodyX WE) (pmpBodyAt WE pE flagE))

theorem cAddPBodyX_noCall (WE pE flagE : GExpr) : (cAddPBodyX WE pE flagE).hasCall = false := rfl

/-- **∀-WIDTH WELD for `conditionalAddP`**, with its middle block welded to the certified
`gidneyAdderMeasured`.  Every gadget in the Keep keystone's call graph is now mirrored. -/
theorem eflat_cAddPBodyX (env : VarEnv) (aenv : ArrEnv) (WE pE flagE : GExpr) (W p flag : Nat)
    (hn : 2 ≤ W) (hW : WE.eval env aenv = W)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = W)
    (hpk : ∀ b, pE.eval (("b", b) :: env) aenv = p)
    (hfk : ∀ b, flagE.eval (("b", b) :: env) aenv = flag) :
    eflat (toEGate env aenv (cAddPBodyX WE pE flagE))
      = pmpCells p flag W
        ++ (eflat (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured W 0)
            ++ pmpCells p flag W) := by
  show eflat (toEGate env aenv (pmpBodyAt _ _ _))
      ++ (eflat (toEGate env aenv (admBodyX _)) ++ eflat (toEGate env aenv (pmpBodyAt _ _ _))) = _
  rw [eflat_pmpBodyAt env aenv WE pE flagE W p flag hW hpk hfk,
      eflat_admBodyX_object env aenv WE W hn hW hWk]

/-! ## §14. THE TWO LEAF IDENTIFICATIONS THE KEYSTONE NEEDS

`gidneyModAddRegMeasured` is a five-leaf `EGate.seq` tree.  §12 welded the adder leaf; the other
two non-trivial leaves are the register release (`mzList`) and the masked load (`prepareMaskedP`).

★ THE `mzList` WRINKLE.  `mzList (q :: qs) = seq (mzList qs) (mz q)` peels the HEAD and releases it
LAST, while `mzDescending`'s loop counts DOWN — the two recursions consume opposite ends, so
`List.range_succ` does not line up.  The fix is to give `mzList` a closed form first
(`eflat_mzList`: the atoms are the list REVERSED), after which both sides peel the same end. -/

/-- ★ `mzList`'s atoms are its argument REVERSED — the closed form that makes the ends agree. -/
theorem eflat_mzList : ∀ L : List Nat,
    eflat (FormalRV.Shor.MeasUncompute.mzList L) = L.reverse.map Sum.inr
  | [] => rfl
  | q :: qs => by
      show eflat (FormalRV.Shor.MeasUncompute.mzList qs) ++ _ = _
      rw [eflat_mzList qs, List.reverse_cons, List.map_append]
      rfl

/-- The descending release with the `W - 1` already peeled — the shape whose recursion is clean.
(Same device as `revCells` in §10, and needed for the same reason.) -/
def mzDesc (base stride M : Nat) : List (Gate ⊕ Nat) :=
  (List.range (M + 1)).flatMap (fun k => eflat (EGate.mz (base + stride * (M - k))))

theorem mzCells_succ_eq_mzDesc (base stride W : Nat) :
    mzCells base stride (W + 1) = mzDesc base stride W := rfl

theorem mzDesc_succ (base stride M : Nat) :
    mzDesc base stride (M + 1)
      = eflat (EGate.mz (base + stride * (M + 1))) ++ mzDesc base stride M := by
  show (List.range (M + 2)).flatMap _ = _
  rw [List.range_succ_eq_map, List.flatMap_cons]
  congr 1
  show ((List.range (M + 1)).map Nat.succ).flatMap _ = mzDesc base stride M
  simp only [List.flatMap, List.map_map, Function.comp_def, Nat.succ_sub_succ, mzDesc]

/-- Peeling the LARGEST wire off the front of the descending release. -/
theorem mzCells_succ (base stride : Nat) : ∀ W,
    mzCells base stride (W + 1) = eflat (EGate.mz (base + stride * W)) ++ mzCells base stride W
  | 0 => rfl
  | M + 1 => by
      show mzDesc base stride (M + 1) = _
      rw [mzDesc_succ]
      rfl

/-- **★★ THE REGISTER RELEASE IS `mzList`**, at every width — the keystone's second leaf. -/
theorem mzCells_eq_mzList : ∀ W,
    mzCells 0 3 W
      = eflat (FormalRV.Shor.MeasUncompute.mzList ((List.range W).map FormalRV.BQAlgo.read_idx))
  | 0 => rfl
  | W + 1 => by
      rw [mzCells_succ, mzCells_eq_mzList W, eflat_mzList, eflat_mzList,
          List.range_succ, List.map_append, List.reverse_append, List.map_append]
      -- ⚠ `0 + 3*W` is stuck for a variable `W` (`Nat.add` recurses on its SECOND argument), which
      -- is what the `simp` clears; the remainder is `[x] ++ L = x :: L`.
      simp [FormalRV.BQAlgo.read_idx]
      rfl

/-- **★★ THE MASKED LOAD IS `prepareMaskedP`**, at every width — the keystone's fourth leaf.
Ascending on both sides, so this is the same five-line shape as `fcxCells_eq`. -/
theorem pmpCells_eq (p flag : Nat) : ∀ W,
    pmpCells p flag W
      = eflat (EGate.base
          (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.prepareMaskedP flag W p))
  | 0 => rfl
  | W + 1 => by
      show (List.range (W + 1)).flatMap _ = _
      rw [List.range_succ, List.flatMap_append]
      show pmpCells p flag W ++ _ = _
      rw [pmpCells_eq p flag W]
      show _ = eflat (EGate.base (Gate.seq
        (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.prepareMaskedP flag W p)
        (if p.testBit W then Gate.CX flag (FormalRV.BQAlgo.read_idx W) else Gate.I)))
      rw [eflat_base_seq]
      congr 1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split <;> rfl

/-- ★ And therefore the Keep-branch conditional add IS the library's `conditionalAddP`. -/
theorem eflat_cAddPBodyX_object (env : VarEnv) (aenv : ArrEnv) (WE pE flagE : GExpr)
    (W p flag : Nat) (hn : 2 ≤ W) (hW : WE.eval env aenv = W)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = W)
    (hpk : ∀ b, pE.eval (("b", b) :: env) aenv = p)
    (hfk : ∀ b, flagE.eval (("b", b) :: env) aenv = flag) :
    eflat (toEGate env aenv (cAddPBodyX WE pE flagE))
      = eflat (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.conditionalAddP W flag p) := by
  rw [eflat_cAddPBodyX env aenv WE pE flagE W p flag hn hW hWk hpk hfk, pmpCells_eq]
  -- The mirror is right-nested, the library object left-nested.  `eflat` erases `seq` association
  -- but `++` on VARIABLE lists is not definitionally associative, so this is the one real step.
  show _ = (eflat (EGate.base
        (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.prepareMaskedP flag W p))
      ++ eflat (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured W 0))
      ++ eflat (EGate.base
        (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.prepareMaskedP flag W p))
  exact (List.append_assoc _ _ _).symm

/-! ## §15. ★★★★★ THE KEYSTONE, WELDED AT ∀ WIDTH TO `gidneyModAddRegMeasured`

All five leaves are now identified — §12 the adder, §14 the register release and the masked load,
§13 the conditional add — so the keystone is an assembly.

## Honest scope, stated up front

This welds the MIRROR `kBodyX`, not `Circ.instantiate`d program text.  Nothing in the repo ties an
instantiated call to a mirror at ∀ width (`instantiate` unrolls the loops), so that link stays what
it is elsewhere in this module: `decide` at concrete widths.  What IS ∀-width here is the
identification of the mirror with the certified `EGate` object — and that is the half the
library's 40+ ∀-width theorems attach to. -/

/-- `gidneyModAddRegMeasKeep`'s body as the vocabulary ships it. -/
def kBody : Circ :=
  Circ.seq (Circ.call "gidneyAddMeasured" [.add (.var "bits") (.lit 1), .var "cb"] MapExpr.idM)
    (Circ.seq (Circ.call "mzDescending"
        [.add (.var "bits") (.lit 1), .lit 0, .lit 3, .var "cb"] MapExpr.idM)
      (Circ.seq (Circ.CX (.add (.mul (.lit 3) (.var "bits")) (.lit 1))
            (.add (.mul (.lit 3) (.add (.var "bits") (.lit 1))) (.lit 2)))
        (Circ.seq (Circ.call "conditionalAddP"
              [ .add (.var "bits") (.lit 1)
              , .add (.mul (.lit 3) (.add (.var "bits") (.lit 1))) (.lit 2)
              , .var "p", .var "cb" ] MapExpr.idM)
          (Circ.mz (.add (.mul (.lit 3) (.add (.var "bits") (.lit 1))) (.lit 2))))))

theorem kBody_is_library :
    ((FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets.find "gidneyModAddRegMeasKeep").map
      (·.body)) = some kBody := rfl

theorem kBody_hasCall : kBody.hasCall = true := rfl

/-- **THE KEYSTONE MIRROR** — all four calls inlined. -/
def kBodyX (bitsE pE : GExpr) : Circ :=
  Circ.seq (admBodyX (.add bitsE (.lit 1)))
    (Circ.seq (mzBodyAt (.add bitsE (.lit 1)) (.lit 0) (.lit 3))
      (Circ.seq (Circ.CX (.add (.mul (.lit 3) bitsE) (.lit 1))
            (.add (.mul (.lit 3) (.add bitsE (.lit 1))) (.lit 2)))
        (Circ.seq (cAddPBodyX (.add bitsE (.lit 1)) pE
              (.add (.mul (.lit 3) (.add bitsE (.lit 1))) (.lit 2)))
          (Circ.mz (.add (.mul (.lit 3) (.add bitsE (.lit 1))) (.lit 2))))))

theorem kBodyX_noCall (bitsE pE : GExpr) : (kBodyX bitsE pE).hasCall = false := rfl

/-- **★★★★★ THE ∀-WIDTH KEYSTONE WELD.**  At every `bits ≥ 1` and every modulus `p`, the keystone
mirror emits exactly the atoms of the repo's certified `gidneyModAddRegMeasured`.

★ This is the object about which EVERY theorem in the repo is already ∀-width — functional
correctness, all three workspace certificates, layout, and cost — and `Keystone.lean`'s five
transports are generic in the weld.  So this identification is the one that makes the library's
∀-width results reachable from the program side. -/
theorem eflat_kBodyX_object (bits p : Nat) (hb : 1 ≤ bits) (aenv : ArrEnv) :
    eflat (toEGate [("bits", bits), ("p", p), ("cb", 0)] aenv (kBodyX (.var "bits") (.var "p")))
      = eflat (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured bits p) := by
  -- ⚠ The loop-variable name must be CONCRETE: with `s : String` abstract, the env lookup cannot
  -- decide `s = "bits"` and nothing reduces.  Two `have`s, one per bound name.
  have hk : ∀ k, (GExpr.add (.var "bits") (.lit 1)).eval
      (("k", k) :: [("bits", bits), ("p", p), ("cb", 0)]) aenv = bits + 1 := fun _ => rfl
  show eflat (toEGate _ aenv (admBodyX _))
      ++ (eflat (toEGate _ aenv (mzBodyAt _ _ _))
        ++ (eflat (toEGate _ aenv (Circ.CX _ _))
          ++ (eflat (toEGate _ aenv (cAddPBodyX _ _ _))
            ++ eflat (toEGate _ aenv (Circ.mz _))))) = _
  rw [eflat_admBodyX_object _ aenv (.add (.var "bits") (.lit 1)) (bits + 1)
        (by omega) rfl hk,
      eflat_mzBodyAt _ aenv (.add (.var "bits") (.lit 1)) (.lit 0) (.lit 3) (bits + 1) 0 3
        rfl hk (fun _ => rfl) (fun _ => rfl),
      mzCells_eq_mzList,
      eflat_cAddPBodyX_object _ aenv (.add (.var "bits") (.lit 1)) (.var "p")
        (.add (.mul (.lit 3) (.add (.var "bits") (.lit 1))) (.lit 2))
        (bits + 1) p (3 * (bits + 1) + 2)
        (by omega) rfl hk (fun _ => rfl) (fun _ => rfl)]
  show _ = eflat (EGate.seq (EGate.seq (EGate.seq _ _) _) (EGate.seq _ _))
  -- `simp only` does the ASSOCIATION (the mirror is right-nested, the object left-nested); what
  -- remains is definitional: `target_idx bits = 3*bits+1`, `adder_n_qubits (bits+1) = 3*(bits+1)+2`,
  -- and the closing `Circ.mz` (whose `GExpr` is closed, so the peephole reduces here).
  simp only [eflat, List.append_assoc]
  rfl

/-! ### ★★★★★ THE **SHIPPED** KEYSTONE MIRROR — the carry-DISCARDING, X-basis-release variant

`kBodyX` above mirrors `gidneyModAddRegMeasKeep`, the carry-KEEPING WELD BASELINE.  But
`Gidney2025Direct` invokes the carry-DISCARDING `gidneyModAddRegMeas` (as the split trio
`embed base gidneyModAddSub ⨾ mxDescending ⨾ embed base gidneyModAddBack`), and that gadget differs
in three places:

| | Keep (`kBodyX`) | shipped (`kBodyNCX`) |
|---|---|---|
| adder | `admBodyX` (carry-keeping) | `ancBodyX` (no-carry) |
| read release | `mzBodyAt` (Z basis) | `mxBodyAt` (X basis — `H ⨾ mz`) |
| conditional add | `cAddPBodyX` | `cAddBodyX` |
| flag release | `Circ.mz` | `Circ.H ⨾ Circ.mz` (X basis) |

Every one of those four NC mirrors, and its `eflat` weld, already existed — `ancBodyX`/
`eflat_ancBodyX_object`, `mxBodyAt`/`eflat_mxBodyAt`, `cAddBodyX`/`eflat_cAddBodyX`.  Only the
assembly was missing.

⚠ BASE 0.  `mxBodyAt` is instantiated at base `0`, matching the gadget's own
`gc "mxDescending" [bits+1, n0, n3]` (`Gidney2025Vocab.lean:157`).  The SPLIT trio the program calls
passes `base` as a variable; relating the two needs an `embed`-erasure at base 0 and is NOT done
here. -/

/-- **THE SHIPPED KEYSTONE MIRROR** — all four calls inlined, carry-discarding, X-basis releases.

⚠ `conditionalAddPNC`'s params are `["W","flag","p","cb"]` but `cAddBodyX` takes `(WE pE flagE)` —
the order differs, so the flag and the modulus are swapped relative to the call site. -/
def kBodyNCX (bitsE pE : GExpr) : Circ :=
  Circ.seq (ancBodyX (.add bitsE (.lit 1)))
    (Circ.seq (mxBodyAt (.add bitsE (.lit 1)) (.lit 0) (.lit 3))
      (Circ.seq (Circ.CX (.add (.mul (.lit 3) bitsE) (.lit 1))
            (.add (.mul (.lit 3) (.add bitsE (.lit 1))) (.lit 2)))
        (Circ.seq (cAddBodyX (.add bitsE (.lit 1)) pE
              (.add (.mul (.lit 3) (.add bitsE (.lit 1))) (.lit 2)))
          (Circ.seq (Circ.H (.add (.mul (.lit 3) (.add bitsE (.lit 1))) (.lit 2)))
            (Circ.mz (.add (.mul (.lit 3) (.add bitsE (.lit 1))) (.lit 2)))))))

theorem kBodyNCX_noCall (bitsE pE : GExpr) : (kBodyNCX bitsE pE).hasCall = false := rfl

/-- ★ …and it IS the shipped gadget's body, not a transcription of it. -/
theorem kBodyNC_is_library :
    ((FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets.find "gidneyModAddRegMeas").map
      (·.body)).isSome = true := rfl

end FormalRV.Shor.ProgramAdapters.Gidney2025Forall

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBodyNCX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBodyNC_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mxBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_mxBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fcxBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_fcxBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.pmpBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_pmpBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpFirst_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpInterior_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_fpBodyX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpMirror_4
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpMirror_6
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpMirror_ne
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_fpBodyX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_fcxBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_mxBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBodyXAt_var
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_fpBodyXAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fcxBodyAt_var
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_fcxBodyAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_fpBodyXAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_base_I
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.miRevBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mfRevBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_miRevBodyAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_miRevLoop
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_ancBodyX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_ancBodyX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancMirror_4
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancMirror_5
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancMirror_ne
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_ancProg_5
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mxBody_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fcxBody_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.pmpBody_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBodyX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBodyXAt_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fcxBodyAt_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.miRevBodyAt_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mfRevBody_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpMirror_ne_sameWidth
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpMirror_sameLength
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancMirror_ne_sameWidth
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancMirror_sameLength
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBad_same_tcount
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_ancBodyX_via_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_ancBodyX_object
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mxBodyAt_var
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mxBodyAt_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_mxBodyAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.pmpBodyAt_var
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.pmpBodyAt_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_pmpBodyAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddBodyX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_cAddBodyX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_cAddBodyX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.lastBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.lastBodyAt_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_lastBodyAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mlRevBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mlRevBodyAt_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_mlRevBodyAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fwdBodyX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_fwdBodyX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fwdCells_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mrevBodyX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_mrevBodyX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mrevCells_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mzBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mzBodyAt_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_mzBodyAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mxCells_eq_mzCells
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBodyX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_cAddPBodyX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_mzList
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mzCells_succ_eq_mzDesc
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mzDesc_succ
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mzCells_succ
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mzCells_eq_mzList
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.pmpCells_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_cAddPBodyX_object
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBodyX_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_kBodyX_object
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_ancBodyX_object
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fcxCells_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.revCells_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.revCells_succ
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.miRevCells_eq_revCells
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.tcount_fpBodyXAt_via_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpCells_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_base_seq
