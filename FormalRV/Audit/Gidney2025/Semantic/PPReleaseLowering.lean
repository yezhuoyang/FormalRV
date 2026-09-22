/-
  FormalRV.Audit.Gidney2025.Semantic.PPReleaseLowering —
  ★★★★★★ **STEP 5 OF `lookupPP`: `powerProductRelease`'s BODY, LOWERED FROM THE PARSE.**

  `PPReleaseCell.lean` proves the SEMANTICS of `ppReleaseCom` — a hand-written `BaseCom`.  That is
  worth nothing until the parsed `.prog` body is shown to LOWER to it, which is what this file does.
  Everything below starts at

      GadgetEnv.find gGadgets "powerProductRelease"

  — the gadget as `70_Gidney2025.prog` declares it, read through `Resource.Bindings`' `prog_env`.

  ── THE ONE PIECE OF ARITHMETIC ────────────────────────────────────────────────
  The `.prog` writes the record slot of trip `(i, S)` as

      cb + (2^i - 1)*2^(k-i) - i + (S - 1)

  and `PPReleaseCell` states the ledger at `cb + wsum (relW k) i + s`, where `relW k i = 2^(k-1-i)-1`
  and `S = 1 + s`.  §1 proves these are the same number.  ⚠ BOTH ARE ℕ-SUBTRACTIONS and the
  identity needs `i < k`; the `requires` does not supply it, the LOOP does (`for 0 ≤ i < k`).

  ⚠ THE SPELLING IS LOAD-BEARING IN THE OTHER DIRECTION TOO: `70_Gidney2025.prog:2100` records that
  `normE` folds `(2^i - 1)*2^(k-i)` to `cb` at the first trip and REFUSES the arithmetically
  identical `2^k - 2^(k-i)`.  So the artifact cannot be re-spelled to make this file shorter.
-/
import FormalRV.Audit.Gidney2025.Semantic.PPReleaseCell
import FormalRV.Audit.Gidney2025.Resource.Bindings
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.Basis.CZBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.PPRelease

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering
  (toBaseCom_seq_some toBaseCom_CX toBaseCom_H toBaseCom_X toBaseCom_measure toBaseCom_cif)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom toBaseCom_cz)
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)
open FormalRV.Examples.MeasAdder (MxLC)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ## §1.  THE SLOT ARITHMETIC — the `.prog`'s spelling IS the ledger's base. -/

/-- ★ `(2^i - 1) * 2^(k-i) = 2^k - 2^(k-i)` for `i ≤ k`, stated additively so no ℕ-subtraction
survives into the caller. -/
theorem prodForm_add (k i : Nat) (hik : i ≤ k) :
    (2 ^ i - 1) * 2 ^ (k - i) + 2 ^ (k - i) = 2 ^ k := by
  have hsplit : (2:Nat) ^ i * 2 ^ (k - i) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hone : (1:Nat) ≤ 2 ^ i := Nat.one_le_two_pow
  calc (2 ^ i - 1) * 2 ^ (k - i) + 2 ^ (k - i)
      = ((2 ^ i - 1) + 1) * 2 ^ (k - i) := by rw [Nat.succ_mul]
    _ = 2 ^ i * 2 ^ (k - i) := by congr 1; omega
    _ = 2 ^ k := hsplit

/-- ★★★★★ **THE ARTIFACT'S SLOT EXPRESSION IS THE LEDGER'S SLOT.**

`cb + (2^i - 1)*2^(k-i) - i + (S - 1)` — as written in `70_Gidney2025.prog` — is
`cb + wsum (relW k) i + s` for `S = 1 + s`.  Neither ℕ-subtraction underflows, and that is where
`i < k` is spent. -/
theorem slot_spelling (k cb i s : Nat) (hik : i < k) :
    cb + (2 ^ i - 1) * 2 ^ (k - i) - i + ((1 + s) - 1) = cb + wsum (relW k) i + s := by
  have hw := wsum_relW k i (by omega)
  have hp := prodForm_add k i (by omega)
  omega


/-! ## §2.  THE PARSE, PINNED.

Every `GExpr` below is transcribed from `GadgetEnv.find gGadgets "powerProductRelease"` and the
transcription is CHECKED by `pprel_is_the_parse` — a `rfl` against the parser's own output.  If the
artifact is edited, that theorem fails; nothing downstream can drift away from the file. -/

/-- the ancilla wire of trip `(i, S)`: `ppBase + S + 2^(k-1-i)`. -/
def ancE (kE pbE : GExpr) : GExpr :=
  (pbE.add (GExpr.var "S")).add
    ((GExpr.lit 2).pow ((kE.sub (GExpr.lit 1)).sub (GExpr.var "i")))

/-- its record slot, EXACTLY as the artifact spells it. -/
def slotE (kE cbE : GExpr) : GExpr :=
  ((cbE.add
      ((((GExpr.lit 2).pow (GExpr.var "i")).sub (GExpr.lit 1)).mul
        ((GExpr.lit 2).pow (kE.sub (GExpr.var "i"))))).sub
    (GExpr.var "i")).add ((GExpr.var "S").sub (GExpr.lit 1))

/-- the `CZ`'s control, and its target. -/
def czCtlE (pbE : GExpr) : GExpr := pbE.add (GExpr.var "S")
def czTgtE (kE abE : GExpr) : GExpr := ((abE.add kE).sub (GExpr.lit 1)).sub (GExpr.var "i")

def relCellCirc (kE abE pbE cbE : GExpr) : Circ :=
  Circ.seq (Circ.H (ancE kE pbE))
    (Circ.seq (Circ.measure (ancE kE pbE) (slotE kE cbE))
      (Circ.cif (slotE kE cbE)
        (Circ.seq (Circ.ctrl (czCtlE pbE) (Circ.Rz (czTgtE kE abE) (GExpr.lit 0)))
          (Circ.X (ancE kE pbE)))))

def relInnerCirc (kE abE pbE cbE : GExpr) : Circ :=
  Circ.forRange "S" (GExpr.lit 1)
    ((GExpr.lit 2).pow ((kE.sub (GExpr.lit 1)).sub (GExpr.var "i"))) (relCellCirc kE abE pbE cbE)

def relOuterCirc (kE abE pbE cbE : GExpr) : Circ :=
  Circ.forRange "i" (GExpr.lit 0) kE (relInnerCirc kE abE pbE cbE)

def relUndoCirc (kE abE pbE : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "i" (GExpr.lit 0) kE
      (Circ.CX (abE.add (GExpr.var "i")) (pbE.add ((GExpr.lit 2).pow (GExpr.var "i")))))
    (Circ.X pbE)

def ppRelBody (kE abE pbE cbE : GExpr) : Circ :=
  Circ.seq (relOuterCirc kE abE pbE cbE) (relUndoCirc kE abE pbE)

/-- ★★★★★ **THE TRANSCRIPTION IS THE FILE.** -/
theorem pprel_is_the_parse :
    (GadgetEnv.find gGadgets "powerProductRelease").map (·.body) = some (ppRelBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb")) := rfl

theorem pprel_params :
    (GadgetEnv.find gGadgets "powerProductRelease").map (·.params)
      = some ["k", "addrBase", "ppBase", "cb"] := rfl

/-! ## §3.  THE CELL LOWERS.

`Circ.CZ a b` is stored as `ctrl a (Rz b 0)` and `Rz _ 0` carries the angle `-(π/2^0)`, so the
lowered five-leaf gate is `controlled_Rz a b (-π)`.  That is the `lam` `PPReleaseCell`'s cell lemma
is instantiated at — it is not a choice, it is what the artifact's `CZ` means. -/

/-- the angle `Circ.CZ` lowers at. -/
noncomputable def lamCZ : ℝ := -Real.pi

/-- ★ …and the lowered `CZ` IS `PPReleaseCell`'s phase leaf, on the nose. -/
theorem czCom_is_controlled_Rz (dim a b : Nat) :
    czCom dim a b = (Com.embedU (BaseUCom.controlled_Rz a b lamCZ) : BaseCom dim) := rfl

/-- ★★★★★ **ONE RELEASE CELL LOWERS TO `relInnerCell`.**

⚠ TWO ENVIRONMENTS: `elabAt` reads the loop-extended `("S", 1+s) :: eenv`; `toBaseCom` reads the
gadget's own `venv` and is never extended.  ⚠ `for 1 <= S` re-indexes: trip `s` carries `S = 1+s`.
⚠ The record slot goes through §1 — the artifact's spelling, not a restatement of the ledger. -/
theorem pprel_cell_lower (dim k addrBase ppBase cb i s gf : Nat) (kE abE pbE cbE : GExpr) (aenv : ArrEnv)
    (eenv venv : VarEnv) (hik : i < k)
    (hk : ∀ x : Nat, kE.eval (("S", x) :: eenv) aenv = k)
    (hab : ∀ x : Nat, abE.eval (("S", x) :: eenv) aenv = addrBase)
    (hpb : ∀ x : Nat, pbE.eval (("S", x) :: eenv) aenv = ppBase)
    (hcbv : ∀ x : Nat, cbE.eval (("S", x) :: eenv) aenv = cb)
    (hi : ∀ x : Nat, (GExpr.var "i").eval (("S", x) :: eenv) aenv = i) :
    (elabAt gGadgets aenv (gf + 6) (("S", 1 + s) :: eenv) (relCellCirc kE abE pbE cbE)).toBaseCom aenv dim venv 0
      = some (relInnerCell dim k addrBase ppBase i (cb + wsum (relW k) i) s lamCZ) := by
  have hS : (GExpr.var "S").eval (("S", 1 + s) :: eenv) aenv = 1 + s := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  have hanc : (ancE kE pbE).eval (("S", 1 + s) :: eenv) aenv = ppBase + (1 + s) + 2 ^ (k - 1 - i) := by
    show pbE.eval _ aenv + (GExpr.var "S").eval _ aenv
        + 2 ^ (kE.eval _ aenv - 1 - (GExpr.var "i").eval _ aenv) = _
    rw [hpb (1 + s), hS, hk (1 + s), hi (1 + s)]
  have hslot : (slotE kE cbE).eval (("S", 1 + s) :: eenv) aenv = cb + wsum (relW k) i + s := by
    show cbE.eval _ aenv
        + (2 ^ (GExpr.var "i").eval _ aenv - 1) * 2 ^ (kE.eval _ aenv
            - (GExpr.var "i").eval _ aenv)
        - (GExpr.var "i").eval _ aenv + ((GExpr.var "S").eval _ aenv - 1) = _
    rw [hcbv (1 + s), hk (1 + s), hi (1 + s), hS]
    exact slot_spelling k cb i s hik
  have hctl : (czCtlE pbE).eval (("S", 1 + s) :: eenv) aenv = ppBase + (1 + s) := by
    show pbE.eval _ aenv + (GExpr.var "S").eval _ aenv = _
    rw [hpb (1 + s), hS]
  have htgt : (czTgtE kE abE).eval (("S", 1 + s) :: eenv) aenv = addrBase + (k - 1 - i) := by
    show abE.eval _ aenv + kE.eval _ aenv - 1
        - (GExpr.var "i").eval _ aenv = _
    rw [hab (1 + s), hk (1 + s), hi (1 + s)]
    omega
  rw [relCellCirc, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz, FormalRV.QParam.elab_X, hanc, hslot, hctl, htgt]
  show (Circ.seq (Circ.H (GExpr.lit _))
      (Circ.seq (Circ.measure (GExpr.lit _) (GExpr.lit _))
        (Circ.cif (GExpr.lit _)
          (Circ.seq (Circ.ctrl (GExpr.lit _) (Circ.Rz (GExpr.lit _) (GExpr.lit 0)))
            (Circ.X (GExpr.lit _)))))).toBaseCom aenv dim venv 0 = _
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_H aenv dim venv _)
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_measure aenv dim venv _ _)
      (toBaseCom_cif aenv dim venv _ _ _
        (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_cz dim _ _ aenv venv)
          (toBaseCom_X aenv dim venv _))))



/-- ★★ **THE ASCENDING LOWERING BRIDGE, WITH THE CELL HYPOTHESIS BOUNDED BY THE TRIP COUNT.**

`BasisRail.toBaseCom_unrollAsc` asks for a lowering at EVERY index.  `powerProductRelease`'s outer
loop cannot supply one: the cell at trip `i` is the inner loop, whose slot arithmetic (§1) needs
`i < k`, and `i < k` is exactly the artifact's own loop bound.  Same defect, same shape, as
`ExE.toBaseCom_unrollAsc_lt` — but that one lands in `comAsc`, not the `List.range` fold every
`MxLC` rule in this lane is stated over. -/
theorem toBaseCom_unrollAsc_lt (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (g : Nat -> Circ) (cell : Nat -> BaseCom dim) :
    ∀ n, (∀ j, j < n → (g j).toBaseCom aenv dim env off = some (cell j)) →
      (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
        = some ((List.range n).foldl (fun acc j => Com.useq acc (cell j)) Com.cskip) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
      intro hg
      rw [FormalRV.QParam.unrollAsc_succ, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      show (match (FormalRV.QParam.unrollAsc g m).toBaseCom aenv dim env off,
                  (g m).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [ih (fun j hj => hg j (by omega)), hg m (by omega)]

/-! ## §4.  THE TWO MEASURED LOOPS LOWER. -/

/-- ★★★★★ **THE INNER LOOP LOWERS TO `relInnerBlk`** — the block `MxLC_relInnerBlk` is about. -/
theorem pprel_inner_lower (dim k addrBase ppBase cb i gf : Nat) (kE abE pbE cbE : GExpr) (aenv : ArrEnv)
    (eenv venv : VarEnv) (hik : i < k)
    (hk0 : kE.eval eenv aenv = k)
    (hi0 : (GExpr.var "i").eval eenv aenv = i)
    (hk : ∀ x : Nat, kE.eval (("S", x) :: eenv) aenv = k)
    (hab : ∀ x : Nat, abE.eval (("S", x) :: eenv) aenv = addrBase)
    (hpb : ∀ x : Nat, pbE.eval (("S", x) :: eenv) aenv = ppBase)
    (hcbv : ∀ x : Nat, cbE.eval (("S", x) :: eenv) aenv = cb)
    (hi : ∀ x : Nat, (GExpr.var "i").eval (("S", x) :: eenv) aenv = i) :
    (elabAt gGadgets aenv (gf + 7) eenv (relInnerCirc kE abE pbE cbE)).toBaseCom aenv dim venv 0
      = some (relInnerBlk dim k addrBase ppBase i (cb + wsum (relW k) i) lamCZ) := by
  rw [relInnerCirc, FormalRV.QParam.elab_forRange]
  have hcnt : ((GExpr.lit 2).pow ((kE.sub (GExpr.lit 1)).sub (GExpr.var "i"))).eval
        eenv aenv - (GExpr.lit 1).eval eenv aenv = 2 ^ (k - 1 - i) - 1 := by
    show 2 ^ (kE.eval eenv aenv - 1 - (GExpr.var "i").eval eenv aenv) - 1 = _
    rw [hk0, hi0]
  have hlo : (GExpr.lit 1).eval eenv aenv = 1 := rfl
  rw [hcnt, hlo]
  exact toBaseCom_unrollAsc aenv dim venv 0 _
    (fun s => relInnerCell dim k addrBase ppBase i (cb + wsum (relW k) i) s lamCZ)
    (fun s => pprel_cell_lower dim k addrBase ppBase cb i s gf kE abE pbE cbE aenv eenv venv hik
      hk hab hpb hcbv hi)
    (2 ^ (k - 1 - i) - 1)

/-- ★★★★★★ **THE OUTER LOOP LOWERS TO `relMeasPhase`** — the whole measured phase, whose ledger
`MxLC_relMeasPhase` proves.  ⚠ The `for 0 <= i < k` bound is what supplies `i < k` to §1; the
`requires` never states it. -/
theorem pprel_outer_lower (dim k addrBase ppBase cb gf : Nat) (kE abE pbE cbE : GExpr) (aenv : ArrEnv) (env venv : VarEnv)
    (hk0 : kE.eval env aenv = k)
    (hki : ∀ x : Nat, kE.eval (("i", x) :: env) aenv = k)
    (hk : ∀ x y : Nat, kE.eval (("S", y) :: ("i", x) :: env) aenv = k)
    (hab : ∀ x y : Nat, abE.eval (("S", y) :: ("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x y : Nat, pbE.eval (("S", y) :: ("i", x) :: env) aenv = ppBase)
    (hcbv : ∀ x y : Nat, cbE.eval (("S", y) :: ("i", x) :: env) aenv = cb) :
    (elabAt gGadgets aenv (gf + 8) env (relOuterCirc kE abE pbE cbE)).toBaseCom aenv dim venv 0
      = some (relMeasPhase dim k addrBase ppBase cb lamCZ) := by
  rw [relOuterCirc, FormalRV.QParam.elab_forRange]
  have hcnt : kE.eval env aenv - (GExpr.lit 0).eval env aenv = k := by
    show kE.eval env aenv - 0 = _
    rw [hk0]
    omega
  have hlo : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [hcnt, hlo]
  -- ⚠ `relMeasPhase` is a `def` and does not unfold for UNIFICATION.
  show _ = some ((List.range k).foldl
    (fun acc i => Com.useq acc (relInnerBlk dim k addrBase ppBase i (cb + wsum (relW k) i) lamCZ))
      Com.cskip)
  refine toBaseCom_unrollAsc_lt aenv dim venv 0 _ _ k (fun i hik => ?_)
  -- the cell at trip `i` is the inner loop, elaborated at `("i", 0 + i) :: env`.
  simp only [Nat.zero_add]
  have hiv : (GExpr.var "i").eval (("i", i) :: env) aenv = i := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  exact pprel_inner_lower dim k addrBase ppBase cb i gf kE abE pbE cbE aenv (("i", i) :: env) venv
    hik (hki i) hiv (fun x => hk i x) (fun x => hab i x) (fun x => hpb i x) (fun x => hcbv i x)
    (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])


/-! ## §5.  THE TRAILING PURE LOOPS, AND THE WHOLE GADGET BODY. -/

/-- ★★★★ **THE UNDO LOOP AND ITS `X` LOWER TO `relUndo`.** -/
theorem pprel_undo_lower (dim k addrBase ppBase gf : Nat) (kE abE pbE cbE : GExpr) (aenv : ArrEnv) (env venv : VarEnv)
    (hk0 : kE.eval env aenv = k)
    (hpb0 : pbE.eval env aenv = ppBase)
    (hab : ∀ x : Nat, abE.eval (("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x : Nat, pbE.eval (("i", x) :: env) aenv = ppBase) :
    (elabAt gGadgets aenv (gf + 8) env (relUndoCirc kE abE pbE)).toBaseCom aenv dim venv 0
      = some (relUndo dim k addrBase ppBase) := by
  rw [relUndoCirc, FormalRV.QParam.elab_seq]
  show _ = some (Com.useq _ _)
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_forRange]
    have hcnt : kE.eval env aenv - (GExpr.lit 0).eval env aenv = k := by
      show kE.eval env aenv - 0 = _
      rw [hk0]; omega
    have hlo : (GExpr.lit 0).eval env aenv = 0 := rfl
    rw [hcnt, hlo]
    refine toBaseCom_unrollAsc aenv dim venv 0 _
      (fun i => Com.embedU (BaseUCom.CNOT (addrBase + i) (ppBase + 2 ^ i))) (fun i => ?_) k
    rw [FormalRV.QParam.elab_CX]
    have h1 : (abE.add (GExpr.var "i")).eval (("i", 0 + i) :: env) aenv
        = addrBase + i := by
      show abE.eval _ aenv + (GExpr.var "i").eval _ aenv = _
      rw [hab (0 + i)]
      have : (GExpr.var "i").eval (("i", 0 + i) :: env) aenv = i := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      rw [this]
    have h2 : (pbE.add ((GExpr.lit 2).pow (GExpr.var "i"))).eval
        (("i", 0 + i) :: env) aenv = ppBase + 2 ^ i := by
      show pbE.eval _ aenv + 2 ^ (GExpr.var "i").eval _ aenv = _
      rw [hpb (0 + i)]
      have : (GExpr.var "i").eval (("i", 0 + i) :: env) aenv = i := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      rw [this]
    rw [h1, h2]
    exact toBaseCom_CX aenv dim venv _ _
  · rw [FormalRV.QParam.elab_X, hpb0]
    exact toBaseCom_X aenv dim venv _

/-- ★★★★★★★★ **`powerProductRelease`'s PARSED BODY LOWERS TO `ppReleaseCom`.**

This is the arrow that makes `PPReleaseCell`'s ledger a statement about the ARTIFACT: `ppReleaseCom`
is no longer a hand-written `BaseCom`, it is what `70_Gidney2025.prog`'s gadget elaborates and
lowers to. -/
theorem pprel_body_lower (dim k addrBase ppBase cb gf : Nat) (kE abE pbE cbE : GExpr) (aenv : ArrEnv) (env venv : VarEnv)
    (hk0 : kE.eval env aenv = k)
    (hpb0 : pbE.eval env aenv = ppBase)
    (habi : ∀ x : Nat, abE.eval (("i", x) :: env) aenv = addrBase)
    (hpbi : ∀ x : Nat, pbE.eval (("i", x) :: env) aenv = ppBase)
    (hki : ∀ x : Nat, kE.eval (("i", x) :: env) aenv = k)
    (hk : ∀ x y : Nat, kE.eval (("S", y) :: ("i", x) :: env) aenv = k)
    (hab : ∀ x y : Nat, abE.eval (("S", y) :: ("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x y : Nat, pbE.eval (("S", y) :: ("i", x) :: env) aenv = ppBase)
    (hcbv : ∀ x y : Nat, cbE.eval (("S", y) :: ("i", x) :: env) aenv = cb) :
    (elabAt gGadgets aenv (gf + 9) env (ppRelBody kE abE pbE cbE)).toBaseCom aenv dim venv 0
      = some (ppReleaseCom dim k addrBase ppBase cb lamCZ) := by
  rw [ppRelBody, FormalRV.QParam.elab_seq]
  show _ = some (Com.useq _ _)
  exact toBaseCom_seq_some aenv dim venv 0 _ _ _ _
    (pprel_outer_lower dim k addrBase ppBase cb gf kE abE pbE cbE aenv env venv hk0 hki hk hab hpb hcbv)
    (pprel_undo_lower dim k addrBase ppBase gf kE abE pbE cbE aenv env venv hk0 hpb0 habi hpbi)


/-! ## §6.  ★★★★★★★★ THE GADGET, END TO END. -/

/-- ★ the ledger width the artifact declares (`c: cb + 2^k - k - 1`) IS the prefix sum §4b folds. -/
theorem relBandWidth (k : Nat) : wsum (relW k) k = 2 ^ k - k - 1 := by
  have := wsum_relW_full k
  omega

/-- ★★★★★★★★ **`powerProductRelease`, AS `70_Gidney2025.prog` DECLARES IT, RETURNS THE WHOLE
POWER-PRODUCT REGISTER TO `|0⟩` AND OWNS EXACTLY THE `2^k - k - 1` RECORD BITS ITS OWN `c:` BAND
DECLARES.**

Read from the file (`pprel_is_the_parse`), elaborated by the real elaborator, lowered by the real
`toBaseCom`, and the resulting channel carries `PPReleaseCell`'s ledger.  No hand-written circuit
appears anywhere in the chain.

⚠ THE THREE WIRE HYPOTHESES ARE THE BLOCK'S OWN `requires` (`addrBase + a <= ppBase`,
`ppBase + 2^a <= dim`, `cb + 2^a - a - 1 <= dim`); the fourth (`ppBase + 2^k <= cb`) is the
record/data separation `lookupPP`'s caller supplies. -/
theorem pprel_release_from_the_parse (dim k addrBase ppBase cb gf : Nat) (kE abE pbE cbE : GExpr) (aenv : ArrEnv)
    (env venv : VarEnv)
    (hpp : ppBase + 2 ^ k ≤ dim) (haddr : addrBase + k ≤ ppBase)
    (hcb : ppBase + 2 ^ k ≤ cb) (hcbd : cb + (2 ^ k - k - 1) ≤ dim)
    (hk0 : kE.eval env aenv = k)
    (hpb0 : pbE.eval env aenv = ppBase)
    (habi : ∀ x : Nat, abE.eval (("i", x) :: env) aenv = addrBase)
    (hpbi : ∀ x : Nat, pbE.eval (("i", x) :: env) aenv = ppBase)
    (hki : ∀ x : Nat, kE.eval (("i", x) :: env) aenv = k)
    (hk : ∀ x y : Nat, kE.eval (("S", y) :: ("i", x) :: env) aenv = k)
    (hab : ∀ x y : Nat, abE.eval (("S", y) :: ("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x y : Nat, pbE.eval (("S", y) :: ("i", x) :: env) aenv = ppBase)
    (hcbv : ∀ x y : Nat, cbE.eval (("S", y) :: ("i", x) :: env) aenv = cb) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets aenv (gf + 9) env (ppRelBody kE abE pbE cbE)).toBaseCom aenv dim venv 0 = some C
        ∧ MxLC dim cb (2 ^ k - k - 1) C
            (fun f => relUndoAll k addrBase ppBase (actFold (relInnerAct ppBase k) k f)) := by
  refine ⟨ppReleaseCom dim k addrBase ppBase cb lamCZ,
    pprel_body_lower dim k addrBase ppBase cb gf kE abE pbE cbE aenv env venv hk0 hpb0 habi hpbi hki hk hab hpb hcbv,
    ?_⟩
  have h := MxLC_ppRelease dim k addrBase ppBase cb lamCZ hpp haddr hcb hcbd
  rwa [relBandWidth k] at h

#verify_clean FormalRV.Audit.Gidney2025.PPRelease.prodForm_add
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.slot_spelling
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_is_the_parse
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_params
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.czCom_is_controlled_Rz
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_cell_lower
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.toBaseCom_unrollAsc_lt
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_inner_lower
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_outer_lower
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_undo_lower
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_body_lower
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.relBandWidth
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_release_from_the_parse

end FormalRV.Audit.Gidney2025.PPRelease
