import FormalRV.Compile.Passes.StreamZ.PairAlgebra

/-!
# Rewriting a window and the theorem for one pair

The contract `KRel` between an original and a rewritten Kraus branch and its lift to a window
(`kraus_rel`); forgetting the fresh records (`Oblivious`, `obs`, `kraus_oblivious`); the windows
`splitAst` and `eraseAst` and `stream_sound_core` for one pair; and the Pauli-product leaves with
the rewrite of a window (`rewrite`, `LeafWin`, `PauliModel`): `stream_sound` for a window of leaves
and `stream_sound_call` for a call through its contract.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open scoped Matrix

namespace FormalRV.Compile.Passes.StreamZ

open FormalRV.PauliRotation

/-! ## §3. Rewriting a window, and forgetting records -/

section Main

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Statements that are neither structure nor a loop: leaves and calls. -/
def IsAtom : QParamPPMAST → Prop
  | .nop | .app _ _ | .cond _ _ | .condNot _ _ | .embed _ _ | .ite _ _ _ | .forRange _ _ _ _
  | .forRangeH _ _ _ _ | .forRangeDown _ _ _ => False
  | _ => True

theorem kraus_atom (K : AtomK d) (ctx : Context) (p : QParamPPMAST) (hp : IsAtom p) (r : Recs) :
    kraus K ctx p r = K ctx p r := by
  cases p <;> first | exact hp.elim | rfl

theorem allAtoms_of_atom (p : QParamPPMAST) (hp : IsAtom p) : AllAtoms (fun _ => True) p := by
  cases p <;> first | exact hp.elim | trivial

/-- The relation of a Kraus branch of a window to the branch of its rewrite: the same records; the
original operator commutes with the three operators of the scratch pair; and the rewrite agrees with
it on `Z_c Z_h = +1`. -/
structure KRel (W : Wires d) (x y : Recs × Matrix d d ℂ) : Prop where
  recs : x.1 = y.1
  commZ : x.2 * W.Z = W.Z * x.2
  commA : x.2 * W.A = W.A * x.2
  commB : x.2 * W.B = W.B * x.2
  agree : y.2 * W.P = x.2 * W.P

/-- The window `U'`, run in the context `ctx'`, rewrites the window `U`, run in `ctx`: the same
structure, the same record read by every `when`, and atoms related by the contract `KRel`. -/
inductive Rewrites (W : Wires d) (K : AtomK d) (ctx ctx' : Context) :
    QParamPPMAST → QParamPPMAST → Prop
  | nop : Rewrites W K ctx ctx' .nop .nop
  | app {a a' b b' : QParamPPMAST} : Rewrites W K ctx ctx' a a' → Rewrites W K ctx ctx' b b' →
      Rewrites W K ctx ctx' (.app a b) (.app a' b')
  | cond {c : CSite} {b b' : QParamPPMAST} : ctx.index c.idx = ctx'.index c.idx →
      Rewrites W K ctx ctx' b b' → Rewrites W K ctx ctx' (.cond c b) (.cond c b')
  | condNot {c : CSite} {b b' : QParamPPMAST} : ctx.index c.idx = ctx'.index c.idx →
      Rewrites W K ctx ctx' b b' → Rewrites W K ctx ctx' (.condNot c b) (.condNot c b')
  | atom {p p' : QParamPPMAST} : IsAtom p → IsAtom p' →
      (∀ r, List.Forall₂ (KRel W) (K ctx p r) (K ctx' p' r)) → Rewrites W K ctx ctx' p p'

theorem Rewrites.window {W : Wires d} {K : AtomK d} {ctx ctx' : Context} {U U' : QParamPPMAST}
    (h : Rewrites W K ctx ctx' U U') : AllAtoms (fun _ => True) U ∧ AllAtoms (fun _ => True) U' := by
  induction h with
  | nop => exact ⟨trivial, trivial⟩
  | app _ _ iha ihb => exact ⟨⟨iha.1, ihb.1⟩, ⟨iha.2, ihb.2⟩⟩
  | cond _ _ ih => exact ih
  | condNot _ _ ih => exact ih
  | atom hp hp' _ => exact ⟨allAtoms_of_atom _ hp, allAtoms_of_atom _ hp'⟩

theorem forall₂_flatMap {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {l : List α} {l' : List β} (h : List.Forall₂ R l l') {f : α → List γ} {g : β → List δ}
    (hf : ∀ x y, R x y → List.Forall₂ S (f x) (g y)) :
    List.Forall₂ S (l.flatMap f) (l'.flatMap g) := by
  induction h with
  | nil => simp
  | cons hxy _ ih =>
      simp only [List.flatMap_cons]
      exact List.rel_append (hf _ _ hxy) ih

theorem forall₂_map {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {l : List α} {l' : List β} (h : List.Forall₂ R l l') {f : α → γ} {g : β → δ}
    (hf : ∀ x y, R x y → S (f x) (g y)) :
    List.Forall₂ S (l.map f) (l'.map g) := by
  induction h with
  | nil => simp
  | cons hxy _ ih => exact List.Forall₂.cons (hf _ _ hxy) ih

theorem forall₂_sum_map {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {f : α → Matrix d d ℂ} {g : β → Matrix d d ℂ}
    (hfg : ∀ x y, R x y → g y = f x) : (l'.map g).sum = (l.map f).sum := by
  induction h with
  | nil => simp
  | cons hxy _ ih => simp [hfg _ _ hxy, ih]

theorem kraus_rel (W : Wires d) (K : AtomK d) (ctx ctx' : Context) {U U' : QParamPPMAST}
    (h : Rewrites W K ctx ctx' U U') (r : Recs) :
    List.Forall₂ (KRel W) (kraus K ctx U r) (kraus K ctx' U' r) := by
  induction h generalizing r with
  | nop =>
      refine List.Forall₂.cons ⟨rfl, by simp, by simp, by simp, rfl⟩ List.Forall₂.nil
  | @app a a' b b' ha hb iha ihb =>
      simp only [kraus]
      refine forall₂_flatMap (iha r) ?_
      intro q q' hq
      rw [← hq.recs]
      refine forall₂_map (ihb q.1) ?_
      intro x y hxy
      have hqP : q.2 * W.P = W.P * q.2 := (W.commute_P_of hq.commZ hq.commA).eq
      refine ⟨hxy.recs, ?_, ?_, ?_, ?_⟩
      · show x.2 * q.2 * W.Z = W.Z * (x.2 * q.2)
        rw [mul_assoc, hq.commZ, ← mul_assoc, hxy.commZ, mul_assoc]
      · show x.2 * q.2 * W.A = W.A * (x.2 * q.2)
        rw [mul_assoc, hq.commA, ← mul_assoc, hxy.commA, mul_assoc]
      · show x.2 * q.2 * W.B = W.B * (x.2 * q.2)
        rw [mul_assoc, hq.commB, ← mul_assoc, hxy.commB, mul_assoc]
      · show y.2 * q'.2 * W.P = x.2 * q.2 * W.P
        calc y.2 * q'.2 * W.P = y.2 * (q'.2 * W.P) := by rw [mul_assoc]
          _ = y.2 * (q.2 * W.P) := by rw [hq.agree]
          _ = y.2 * (W.P * q.2) := by rw [hqP]
          _ = (y.2 * W.P) * q.2 := by rw [mul_assoc]
          _ = (x.2 * W.P) * q.2 := by rw [hxy.agree]
          _ = x.2 * (W.P * q.2) := by rw [mul_assoc]
          _ = x.2 * (q.2 * W.P) := by rw [hqP]
          _ = x.2 * q.2 * W.P := by rw [mul_assoc]
  | @cond c b b' hc hb ih =>
      simp only [kraus, ← hc]
      split
      · exact ih r
      · exact List.Forall₂.cons ⟨rfl, by simp, by simp, by simp, rfl⟩ List.Forall₂.nil
  | @condNot c b b' hc hb ih =>
      simp only [kraus, ← hc]
      split
      · exact List.Forall₂.cons ⟨rfl, by simp, by simp, by simp, rfl⟩ List.Forall₂.nil
      · exact ih r
  | atom hp hp' hat =>
      rw [kraus_atom K ctx _ hp, kraus_atom K ctx' _ hp']
      exact hat r

/-! ### Forgetting the fresh records -/

/-- Two record states agree outside `slot`. -/
def Same (slot : CReg → Nat → Prop) (r r' : Recs) : Prop :=
  ∀ reg i, ¬ slot reg i → r reg i = r' reg i

/-- The records `r1`, with the slots overwritten by `r0`. -/
noncomputable def ovr (slot : CReg → Nat → Prop) (r0 r1 : Recs) : Recs :=
  fun reg i => if slot reg i then r0 reg i else r1 reg i

/-- A Kraus map that neither reads nor writes the slots: from records that differ only on the slots
it gives the same branches, with the slots carrying the new records. -/
def Oblivious (slot : CReg → Nat → Prop) (L : Recs → KList d) : Prop :=
  ∀ r r', Same slot r r' → L r' = (L r).map fun q => (ovr slot r' q.1, q.2)

theorem ovr_of_same {slot : CReg → Nat → Prop} {r r' : Recs} (h : Same slot r r') :
    ovr slot r' r = r' := by
  funext reg i
  by_cases hs : slot reg i
  · simp [ovr, hs]
  · simp [ovr, hs, h reg i hs]

theorem ovr_ovr (slot : CReg → Nat → Prop) (r' q q' : Recs) :
    ovr slot (ovr slot r' q) q' = ovr slot r' q' := by
  funext reg i
  by_cases hs : slot reg i <;> simp [ovr, hs]

theorem same_ovr_self (slot : CReg → Nat → Prop) (r' q : Recs) : Same slot q (ovr slot r' q) := by
  intro reg i hs; simp [ovr, hs]

theorem same_ovr_iff {slot FS : CReg → Nat → Prop} (hs : ∀ reg i, slot reg i → FS reg i)
    (r0 r1 rec : Recs) : Same FS (ovr slot r0 r1) rec ↔ Same FS r1 rec := by
  constructor
  · intro h reg i hf
    have := h reg i hf
    have hn : ¬ slot reg i := fun h' => hf (hs _ _ h')
    simpa [ovr, hn] using! this
  · intro h reg i hf
    have hn : ¬ slot reg i := fun h' => hf (hs _ _ h')
    simpa [ovr, hn] using! h reg i hf

/-- The atoms of a window that is oblivious to the slots: every atom is, and no `when` or `when !`
reads one. -/
inductive Obl (slot : CReg → Nat → Prop) (K : AtomK d) (ctx : Context) : QParamPPMAST → Prop
  | nop : Obl slot K ctx .nop
  | app {a b : QParamPPMAST} : Obl slot K ctx a → Obl slot K ctx b → Obl slot K ctx (.app a b)
  | cond {c : CSite} {b : QParamPPMAST} : ¬ slot c.reg (ctx.index c.idx) → Obl slot K ctx b →
      Obl slot K ctx (.cond c b)
  | condNot {c : CSite} {b : QParamPPMAST} : ¬ slot c.reg (ctx.index c.idx) → Obl slot K ctx b →
      Obl slot K ctx (.condNot c b)
  | atom {p : QParamPPMAST} : IsAtom p → Oblivious slot (K ctx p) → Obl slot K ctx p

theorem kraus_oblivious {slot : CReg → Nat → Prop} {K : AtomK d} {ctx : Context}
    {U : QParamPPMAST} (h : Obl slot K ctx U) : Oblivious slot (kraus K ctx U) := by
  induction h with
  | nop =>
      intro r r' hr
      simp [kraus, ovr_of_same hr]
  | @app a b ha hb iha ihb =>
      intro r r' hr
      simp only [kraus]
      rw [iha r r' hr, List.flatMap_map, List.map_flatMap]
      congr 1
      funext q
      rw [ihb q.1 (ovr slot r' q.1) (same_ovr_self slot r' q.1)]
      simp [List.map_map, Function.comp_def, ovr_ovr]
  | @cond c b hs hb ih =>
      intro r r' hr
      have hrr : r' c.reg (ctx.index c.idx) = r c.reg (ctx.index c.idx) := (hr _ _ hs).symm
      simp only [kraus, hrr]
      split
      · exact ih r r' hr
      · simp [ovr_of_same hr]
  | @condNot c b hs hb ih =>
      intro r r' hr
      have hrr : r' c.reg (ctx.index c.idx) = r c.reg (ctx.index c.idx) := (hr _ _ hs).symm
      simp only [kraus, hrr]
      split
      · simp [ovr_of_same hr]
      · exact ih r r' hr
  | atom hp hob =>
      intro r r' hr
      rw [kraus_atom K ctx _ hp, kraus_atom K ctx _ hp]
      exact hob r r' hr

end Main


/-! ## §4. The pair `splitZ` / `eraseZ`, and the theorem -/

section Assembly

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The branches of a state, with the records outside `FS` equal to `rec` kept and the others
traced out (summed over). -/
noncomputable def obs (FS : CReg → Nat → Prop) (res : Result (Density d)) (rec : Recs) : Density d :=
  match res with
  | .error _ => 0
  | .ok ss => (ss.map fun t => if Same FS t.records rec then t.quantum else 0).sum

/-- `obs` of a Kraus list, on the density matrix `ρ`. -/
noncomputable def osum (FS : CReg → Nat → Prop) (L : KList d) (ρ : Matrix d d ℂ) (rec : Recs) :
    Matrix d d ℂ :=
  (L.map fun q => if Same FS q.1 rec then sand q.2 ρ else 0).sum

theorem obs_applyK (FS : CReg → Nat → Prop) (L : KList d) (s : State (Density d)) (rec : Recs) :
    obs FS (.ok (applyK L s)) rec = osum FS L s.quantum rec := by
  simp [obs, osum, applyK, sand, List.map_map, Function.comp_def]

theorem osum_append (FS : CReg → Nat → Prop) (A B : KList d) (ρ : Matrix d d ℂ) (rec : Recs) :
    osum FS (A ++ B) ρ rec = osum FS A ρ rec + osum FS B ρ rec := by
  simp [osum]

theorem osum_flatMap (FS : CReg → Nat → Prop) {α : Type*} (l : List α) (f : α → KList d)
    (ρ : Matrix d d ℂ) (rec : Recs) :
    osum FS (l.flatMap f) ρ rec = (l.map fun x => osum FS (f x) ρ rec).sum := by
  induction l with
  | nil => simp [osum]
  | cons x xs ih => simp [List.flatMap_cons, osum_append, ih]

theorem osum_comp (FS : CReg → Nat → Prop) (q : Recs × Matrix d d ℂ) (M : KList d)
    (ρ : Matrix d d ℂ) (rec : Recs) :
    osum FS (M.map fun q' => (q'.1, q'.2 * q.2)) ρ rec = osum FS M (sand q.2 ρ) rec := by
  simp [osum, List.map_map, Function.comp_def, sand_mul]

theorem osum_app (FS : CReg → Nat → Prop) (K : AtomK d) (ctx : Context) (a b : QParamPPMAST)
    (r : Recs) (ρ : Matrix d d ℂ) (rec : Recs) :
    osum FS (kraus K ctx (.app a b) r) ρ rec
      = ((kraus K ctx a r).map fun q => osum FS (kraus K ctx b q.1) (sand q.2 ρ) rec).sum := by
  simp only [kraus]
  rw [osum_flatMap]
  simp only [osum_comp]

/-- `split_z c → h` (`Ppm_transfer.split_z_at`): measure `X_h`, correct by `Z_h`, measure
`Z_c Z_h`, correct by `X_h`; the records are `x0` and `x1`. -/
def splitAst (c h x0 x1 : GExpr) : QParamPPMAST :=
  .app (.measP [⟨h, .x, .q⟩] ⟨x0, .c⟩)
    (.app (.cond ⟨x0, .c⟩ (.frameP [⟨h, .z, .q⟩]))
      (.app (.measP [⟨c, .z, .q⟩, ⟨h, .z, .q⟩] ⟨x1, .c⟩)
        (.cond ⟨x1, .c⟩ (.frameP [⟨h, .x, .q⟩]))))

/-- `erase_z_branch c ← h` (`Ppm_transfer.erase_z_branch_at`): measure `X_h`, correct `Z_c`, `Z_h`;
the record is `x2`. -/
def eraseAst (c h x2 : GExpr) : QParamPPMAST :=
  .app (.measP [⟨h, .x, .q⟩] ⟨x2, .c⟩)
    (.app (.cond ⟨x2, .c⟩ (.frameP [⟨c, .z, .q⟩])) (.cond ⟨x2, .c⟩ (.frameP [⟨h, .z, .q⟩])))

/-- The two Kraus branches of a measurement of `M`, recorded at `reg[i]`. -/
noncomputable def measK (M : Matrix d d ℂ) (reg : CReg) (i : Nat) (r : Recs) : KList d :=
  [(writeRec r reg i false, projHalf M false), (writeRec r reg i true, projHalf M true)]

/-- What the Kraus map `K` does to the seven atoms of the pair: measurements of the Pauli products
`X_h`, `Z_c Z_h`, and frames `Z_h`, `X_h`, `Z_c`. -/
structure PairAtoms (W : Wires d) (K : AtomK d) (ctx : Context) (c h x0 x1 x2 : GExpr) : Prop where
  mx0 : ∀ r, K ctx (.measP [⟨h, .x, .q⟩] ⟨x0, .c⟩) r = measK W.B .c (ctx.index x0) r
  zh : ∀ r, K ctx (.frameP [⟨h, .z, .q⟩]) r = [(r, W.A)]
  mzz : ∀ r, K ctx (.measP [⟨c, .z, .q⟩, ⟨h, .z, .q⟩] ⟨x1, .c⟩) r
      = measK (W.Z * W.A) .c (ctx.index x1) r
  xh : ∀ r, K ctx (.frameP [⟨h, .x, .q⟩]) r = [(r, W.B)]
  mx2 : ∀ r, K ctx (.measP [⟨h, .x, .q⟩] ⟨x2, .c⟩) r = measK W.B .c (ctx.index x2) r
  zc : ∀ r, K ctx (.frameP [⟨c, .z, .q⟩]) r = [(r, W.Z)]

/-- The three fresh records: `c[x0]`, `c[x1]`, `c[x2]`. -/
def slotOf (ctx : Context) (x0 x1 x2 : GExpr) : CReg → Nat → Prop :=
  fun reg i => reg = .c ∧ (i = ctx.index x0 ∨ i = ctx.index x1 ∨ i = ctx.index x2)

@[simp] theorem writeRec_same (r : Recs) (reg : CReg) (i : Nat) (b : Bool) :
    writeRec r reg i b reg i = b := by simp [writeRec]

theorem same_refl (slot : CReg → Nat → Prop) (r : Recs) : Same slot r r := fun _ _ _ => rfl

theorem same_trans {slot : CReg → Nat → Prop} {r r' r'' : Recs} (h : Same slot r r')
    (h' : Same slot r' r'') : Same slot r r'' := fun reg i hs => (h reg i hs).trans (h' reg i hs)

theorem same_write (slot : CReg → Nat → Prop) (r : Recs) (reg : CReg) (i : Nat) (b : Bool)
    (hs : slot reg i) : Same slot r (writeRec r reg i b) := by
  intro reg' i' hn
  have : ¬ (reg' = reg ∧ i' = i) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hs)
  simp [writeRec, this]

theorem same_write_iff {FS : CReg → Nat → Prop} {reg : CReg} {i : Nat} (hFS : FS reg i)
    (r : Recs) (b : Bool) (rec : Recs) : Same FS (writeRec r reg i b) rec ↔ Same FS r rec := by
  constructor
  · intro h reg' i' hn
    have : ¬ (reg' = reg ∧ i' = i) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hFS)
    simpa [writeRec, this] using! h reg' i' hn
  · intro h reg' i' hn
    have : ¬ (reg' = reg ∧ i' = i) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hFS)
    simpa [writeRec, this] using! h reg' i' hn

@[simp] theorem kraus_measP (K : AtomK d) (ctx : Context) (ps : List PFactorS) (dst : CSite) (r : Recs) :
    kraus K ctx (.measP ps dst) r = K ctx (.measP ps dst) r := rfl

@[simp] theorem kraus_frameP (K : AtomK d) (ctx : Context) (ps : List PFactorS) (r : Recs) :
    kraus K ctx (.frameP ps) r = K ctx (.frameP ps) r := rfl

theorem kraus_erase {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) (r : Recs) :
    kraus K ctx (eraseAst c h x2) r
      = [(writeRec r .c (ctx.index x2) false, W.eraseK false),
         (writeRec r .c (ctx.index x2) true, W.eraseK true)] := by
  simp [eraseAst, kraus, hP.mx2, hP.zc, hP.zh, measK, Wires.eraseK, Wires.corr]

theorem kraus_split {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) (r : Recs) :
    kraus K ctx (splitAst c h x0 x1) r
      = [(writeRec (writeRec r .c (ctx.index x0) false) .c (ctx.index x1) false, W.splitK false false),
         (writeRec (writeRec r .c (ctx.index x0) false) .c (ctx.index x1) true, W.splitK false true),
         (writeRec (writeRec r .c (ctx.index x0) true) .c (ctx.index x1) false, W.splitK true false),
         (writeRec (writeRec r .c (ctx.index x0) true) .c (ctx.index x1) true, W.splitK true true)] := by
  simp [splitAst, kraus, hP.mx0, hP.zh, hP.mzz, hP.xh, measK, Wires.splitK, Wires.corr, mul_assoc]

end Assembly


section Core

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem osum_erase {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) {FS : CReg → Nat → Prop} (hFS : FS .c (ctx.index x2))
    (r2 : Recs) (ρ2 : Matrix d d ℂ) (rec : Recs) :
    osum FS (kraus K ctx (eraseAst c h x2) r2) ρ2 rec
      = if Same FS r2 rec then ∑ b : Bool, sand (W.eraseK b) ρ2 else 0 := by
  rw [kraus_erase hP]
  simp only [osum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, same_write_iff hFS,
    add_zero]
  rw [Fintype.sum_bool]
  split_ifs <;> simp [add_comm]

/-- The middle of the composite, from any records that agree with `r` outside the slots: the
Kraus branches of the rewritten window, each followed by `eraseZ`, with the records outside `FS`
compared with `rec`.  It does not depend on the records the split left in the slots. -/
theorem mid_osum {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) {FS : CReg → Nat → Prop}
    (hFS : ∀ reg i, slotOf ctx x0 x1 x2 reg i → FS reg i)
    {U' : QParamPPMAST} (hobl : Obl (slotOf ctx x0 x1 x2) K ctx U')
    (r R : Recs) (hR : Same (slotOf ctx x0 x1 x2) r R) (ρ1 : Matrix d d ℂ) (rec : Recs) :
    osum FS (kraus K ctx (.app U' (eraseAst c h x2)) R) ρ1 rec
      = ((kraus K ctx U' r).map fun q =>
          if Same FS q.1 rec then ∑ b : Bool, sand (W.eraseK b) (sand q.2 ρ1) else 0).sum := by
  have h2 : FS .c (ctx.index x2) := hFS _ _ ⟨rfl, Or.inr (Or.inr rfl)⟩
  rw [osum_app, kraus_oblivious hobl r R hR, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp, osum_erase hP h2, same_ovr_iff hFS]

/-- **`stream_sound`, abstractly.**  The window `U'` rewrites `U` (its atoms are related by the
contract `KRel`: the original's Kraus operators commute with the scratch pair `Z_c`, `Z_h`, `X_h`,
and the rewrite's agree with them on `Z_c Z_h = +1`), and `U'` neither reads nor writes the three
fresh records `c[x0]`, `c[x1]`, `c[x2]`.  Then `splitZ ;; U' ;; eraseZ`, with the records in `FS`
(containing the three) traced out, is `U` followed by the reset of `h` to `|+⟩`: for every state
and every record valuation.  The branch semantics is `Instrument.evalBody`. -/
theorem stream_sound_core {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2)
    {U U' : QParamPPMAST} (hrew : Rewrites W K ctx ctx U U')
    {FS : CReg → Nat → Prop} (hFS : ∀ reg i, slotOf ctx x0 x1 x2 reg i → FS reg i)
    (hobl : Obl (slotOf ctx x0 x1 x2) K ctx U')
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx
        (.app (splitAst c h x0 x1) (.app U' (eraseAst c h x2))) s) rec
      = W.reset (obs FS (evalBody (krausAlg K) (krausCall K) ctx U s) rec) := by
  obtain ⟨hU, hU'⟩ := hrew.window
  have hsplit : AllAtoms (fun _ => True) (splitAst c h x0 x1) := by simp [splitAst, AllAtoms]
  have herase : AllAtoms (fun _ => True) (eraseAst c h x2) := by simp [eraseAst, AllAtoms]
  have hcomp : AllAtoms (fun _ => True)
      (.app (splitAst c h x0 x1) (.app U' (eraseAst c h x2))) := ⟨hsplit, hU', herase⟩
  rw [evalBody_kraus K ctx _ hcomp s, evalBody_kraus K ctx U hU s, obs_applyK, obs_applyK]
  generalize s.records = r
  generalize s.quantum = ρ
  have hsl : ∀ b0 b1, Same (slotOf ctx x0 x1 x2) r
      (writeRec (writeRec r .c (ctx.index x0) b0) .c (ctx.index x1) b1) := by
    intro b0 b1
    exact same_trans (same_write _ r .c _ b0 ⟨rfl, Or.inl rfl⟩)
      (same_write _ _ .c _ b1 ⟨rfl, Or.inr (Or.inl rfl)⟩)
  set T : Matrix d d ℂ → Matrix d d ℂ := fun ρ1 =>
    ((kraus K ctx U' r).map fun q =>
      if Same FS q.1 rec then ∑ b : Bool, sand (W.eraseK b) (sand q.2 ρ1) else 0).sum with hT
  have hTadd : ∀ X Y, T (X + Y) = T X + T Y := by
    intro X Y
    simp only [hT, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro q _
    split_ifs
    · simp [sand_add, Finset.sum_add_distrib]
    · simp
  have hmid : ∀ b0 b1 ρ1, osum FS (kraus K ctx (.app U' (eraseAst c h x2))
      (writeRec (writeRec r .c (ctx.index x0) b0) .c (ctx.index x1) b1)) ρ1 rec = T ρ1 :=
    fun b0 b1 ρ1 => mid_osum hP hFS hobl r _ (hsl b0 b1) ρ1 rec
  rw [osum_app, kraus_split hP]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmid]
  rw [← hTadd, ← hTadd, ← hTadd]
  have hsum : sand (W.splitK false false) ρ + (sand (W.splitK false true) ρ
      + (sand (W.splitK true false) ρ + sand (W.splitK true true) ρ))
      = ∑ b0 : Bool, ∑ b1 : Bool, sand (W.splitK b0 b1) ρ := by
    simp [Fintype.sum_bool]
    abel
  rw [hsum]
  have hrel := kraus_rel W K ctx ctx hrew r
  rw [osum, W.reset_listSum, List.map_map]
  simp only [Function.comp_def, W.reset_ite]
  refine forall₂_sum_map hrel ?_
  intro p q hpq
  rw [← hpq.recs]
  split_ifs
  · exact W.core p.2 q.2 ρ hpq.commZ hpq.commA hpq.commB hpq.agree
  · rfl

end Core


/-! ## §5. The Pauli-product leaves, and the rewrite of a window -/

section Pauli

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The pass's replacement of one factor: `Z_c` becomes `Z_h` (the other factors are kept). -/
noncomputable def rwFactor (c h : GExpr) (f : PFactorS) : PFactorS :=
  if f.reg = .q ∧ f.qubit = c then { f with qubit := h } else f

/-- The rewrite of a window by the pass: every factor on the data wire `c` is moved to `h`.  (A
`meas q` is the Z-measurement of `q`.) -/
noncomputable def rewrite (c h : GExpr) : QParamPPMAST → QParamPPMAST
  | .nop => .nop
  | .app a b => .app (rewrite c h a) (rewrite c h b)
  | .cond s b => .cond s (rewrite c h b)
  | .condNot s b => .condNot s (rewrite c h b)
  | .measP ps dst => .measP (ps.map (rwFactor c h)) dst
  | .frameP ps => .frameP (ps.map (rwFactor c h))
  | .meas q dst => .meas (if q = c then h else q) dst
  | .ppmRot neg ps e m al ah cl cH => .ppmRot neg (ps.map (rwFactor c h)) e m al ah cl cH
  | p => p

/-- Every factor on the data wire `c` is `Z`. -/
def ZOnly (c : GExpr) (ps : List PFactorS) : Prop :=
  ∀ f ∈ ps, f.reg = .q → f.qubit = c → f.kind = .z

/-- No factor is on the data wire `h`. -/
def Avoids (h : GExpr) (ps : List PFactorS) : Prop :=
  ∀ f ∈ ps, f.reg = .q → f.qubit ≠ h

theorem isAtom_rewrite (c h : GExpr) (p : QParamPPMAST) (hp : IsAtom p) : IsAtom (rewrite c h p) := by
  cases p <;> first | exact hp.elim | simp [rewrite, IsAtom]

/-- The Kraus map of the Pauli-product leaves: a measurement of `axis ps` records its outcome, a
frame applies `axis ps`; every other atom is `other`.  A `meas q` measures `Z_q`. -/
noncomputable def pauliK (axis : Context → List PFactorS → Matrix d d ℂ) (other : AtomK d) : AtomK d :=
  fun ctx p r => match p with
    | .measP ps dst => measK (axis ctx ps) dst.reg (ctx.index dst.idx) r
    | .frameP ps => [(r, axis ctx ps)]
    | .meas q dst => measK (axis ctx [⟨q, .z, .q⟩]) .c (ctx.index dst) r
    | _ => other ctx p r

/-- The measurement leaf of `Instrument` (`sourceMeasurement`, with no parent checks) is the Kraus
form of the Pauli-product measurement: a Hermitian involutive axis. -/
theorem krausAlg_measP (axis : Context → List PFactorS → Matrix d d ℂ) (other : AtomK d)
    (ctx : Context) (hherm : ∀ ps, (axis ctx ps)ᴴ = axis ctx ps) (ps : List PFactorS) (dst : CSite)
    (s : State (Density d)) :
    krausAlg (pauliK axis other) ctx (.measP ps dst) s
      = sourceMeasurement ⟨axis ctx ps, [], 0, 0⟩ dst.reg (ctx.index dst.idx) s := by
  simp only [krausAlg, pauliK, applyK, measK, sourceMeasurement, measuredState, List.map_cons,
    List.map_nil, projHalf_hermitian _ (hherm ps)]
  rfl

theorem projHalf_comm {M X : Matrix d d ℂ} (h : M * X = X * M) (b : Bool) :
    projHalf M b * X = X * projHalf M b := by
  cases b
  · rw [projHalf_false']
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h]
  · rw [projHalf_true']
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, h]

theorem projHalf_agree {M M' X : Matrix d d ℂ} (h : M' * X = M * X) (b : Bool) :
    projHalf M' b * X = projHalf M b * X := by
  cases b
  · simp only [projHalf_false', smul_mul_assoc, add_mul, one_mul, h]
  · simp only [projHalf_true', smul_mul_assoc, sub_mul, one_mul, h]

/-- A Pauli-product axis commutes with the three operators of the scratch pair. -/
def Comm3 (W : Wires d) (M : Matrix d d ℂ) : Prop :=
  M * W.Z = W.Z * M ∧ M * W.A = W.A * M ∧ M * W.B = W.B * M

theorem forall₂_measK (W : Wires d) {M M' : Matrix d d ℂ} (hc : Comm3 W M)
    (hag : M' * W.P = M * W.P) (reg : CReg) (i : Nat) (r : Recs) :
    List.Forall₂ (KRel W) (measK M reg i r) (measK M' reg i r) := by
  obtain ⟨hZ, hA, hB⟩ := hc
  refine List.Forall₂.cons ⟨rfl, projHalf_comm hZ _, projHalf_comm hA _, projHalf_comm hB _,
    projHalf_agree hag _⟩ (List.Forall₂.cons ⟨rfl, projHalf_comm hZ _, projHalf_comm hA _,
    projHalf_comm hB _, projHalf_agree hag _⟩ List.Forall₂.nil)

theorem forall₂_frame (W : Wires d) {M M' : Matrix d d ℂ} (hc : Comm3 W M)
    (hag : M' * W.P = M * W.P) (r : Recs) :
    List.Forall₂ (KRel W) [(r, M)] [(r, M')] :=
  List.Forall₂.cons ⟨rfl, hc.1, hc.2.1, hc.2.2, hag⟩ List.Forall₂.nil

/-- The properties of the Pauli-product interpretation `axis` that the pass uses, for the cold wire
`c` and the scratch wire `h` of one pair: axes are Hermitian; the five products of the pair are the
operators of `W`; an axis that reads `c` only as `Z` and does not touch `h` commutes with the pair
and, with `Z_c` moved to `Z_h`, agrees with itself on `Z_c Z_h = +1`.  (For `axisMat` these are the
rules for commuting Pauli products on distinct wires.) -/
structure PauliModel (W : Wires d) (axis : Context → List PFactorS → Matrix d d ℂ) (ctx : Context)
    (c h : GExpr) : Prop where
  herm : ∀ ps, (axis ctx ps)ᴴ = axis ctx ps
  zc : axis ctx [⟨c, .z, .q⟩] = W.Z
  zh : axis ctx [⟨h, .z, .q⟩] = W.A
  xh : axis ctx [⟨h, .x, .q⟩] = W.B
  zz : axis ctx [⟨c, .z, .q⟩, ⟨h, .z, .q⟩] = W.Z * W.A
  comm : ∀ ps, ZOnly c ps → Avoids h ps → Comm3 W (axis ctx ps)
  agree : ∀ ps, ZOnly c ps → Avoids h ps →
    axis ctx (ps.map (rwFactor c h)) * W.P = axis ctx ps * W.P

theorem PauliModel.pairAtoms {W : Wires d} {axis : Context → List PFactorS → Matrix d d ℂ}
    {ctx : Context} {c h : GExpr} (hM : PauliModel W axis ctx c h) (other : AtomK d)
    (x0 x1 x2 : GExpr) : PairAtoms W (pauliK axis other) ctx c h x0 x1 x2 :=
  { mx0 := fun r => by simp [pauliK, hM.xh]
    zh := fun r => by simp [pauliK, hM.zh]
    mzz := fun r => by simp [pauliK, hM.zz]
    xh := fun r => by simp [pauliK, hM.xh]
    mx2 := fun r => by simp [pauliK, hM.xh]
    zc := fun r => by simp [pauliK, hM.zc] }

/-- The contract of an atom the Pauli interpretation does not cover (a magic-state rotation, a
preparation, a gadget call): its rewrite's Kraus branches agree with its own on `Z_c Z_h = +1`, its
own commute with the pair, and the rewrite is oblivious to the fresh records. -/
def OtherOK (W : Wires d) (other : AtomK d) (ctx : Context) (c h : GExpr)
    (slot : CReg → Nat → Prop) (p : QParamPPMAST) : Prop :=
  (∀ r, List.Forall₂ (KRel W) (other ctx p r) (other ctx (rewrite c h p) r))
    ∧ Oblivious slot (other ctx (rewrite c h p))

/-- A window the pass may rewrite: `Z`-only reads of `c`, no touch of `h`, no use of the fresh
slots, and every other atom within its contract. -/
def LeafWin (W : Wires d) (other : AtomK d) (ctx : Context) (c h : GExpr)
    (slot : CReg → Nat → Prop) : QParamPPMAST → Prop
  | .nop => True
  | .app a b => LeafWin W other ctx c h slot a ∧ LeafWin W other ctx c h slot b
  | .cond s b => ¬ slot s.reg (ctx.index s.idx) ∧ LeafWin W other ctx c h slot b
  | .condNot s b => ¬ slot s.reg (ctx.index s.idx) ∧ LeafWin W other ctx c h slot b
  | .measP ps dst => ZOnly c ps ∧ Avoids h ps ∧ ¬ slot dst.reg (ctx.index dst.idx)
  | .frameP ps => ZOnly c ps ∧ Avoids h ps
  | .meas q dst => q ≠ h ∧ ¬ slot .c (ctx.index dst)
  | .embed _ _ => False
  | .ite _ _ _ => False
  | .forRange _ _ _ _ => False
  | .forRangeH _ _ _ _ => False
  | .forRangeDown _ _ _ => False
  | p => OtherOK W other ctx c h slot p

theorem oblivious_measK (slot : CReg → Nat → Prop) (M : Matrix d d ℂ) (reg : CReg) (i : Nat)
    (hn : ¬ slot reg i) : Oblivious slot (measK M reg i) := by
  intro r r' hr
  simp only [measK, List.map_cons, List.map_nil]
  have key : ∀ b, writeRec r' reg i b = ovr slot r' (writeRec r reg i b) := by
    intro b
    funext reg' i'
    by_cases hs : slot reg' i'
    · have hne : ¬ (reg' = reg ∧ i' = i) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hs)
      simp [ovr, hs, writeRec, hne]
    · have := hr reg' i' hs
      by_cases he : reg' = reg ∧ i' = i
      · obtain ⟨h1, h2⟩ := he
        subst h1; subst h2
        simp [ovr, writeRec, hn]
      · simp [ovr, hs, writeRec, he, this]
  rw [key false, key true]

theorem oblivious_frame (slot : CReg → Nat → Prop) (M : Matrix d d ℂ) :
    Oblivious slot (fun r => [(r, M)]) := by
  intro r r' hr
  simp [ovr_of_same hr]

theorem leafWin_rewrites {W : Wires d} {axis : Context → List PFactorS → Matrix d d ℂ}
    {other : AtomK d} {ctx : Context} {c h : GExpr} (hM : PauliModel W axis ctx c h)
    {slot : CReg → Nat → Prop} {U : QParamPPMAST} (hU : LeafWin W other ctx c h slot U) :
    Rewrites W (pauliK axis other) ctx ctx U (rewrite c h U) := by
  induction U with
  | nop => exact Rewrites.nop
  | app a b iha ihb => exact Rewrites.app (iha hU.1) (ihb hU.2)
  | cond s b ih => exact Rewrites.cond rfl (ih hU.2)
  | condNot s b ih => exact Rewrites.condNot rfl (ih hU.2)
  | measP ps dst =>
      obtain ⟨hz, ha, _⟩ := hU
      refine Rewrites.atom trivial (isAtom_rewrite c h _ trivial) fun r => ?_
      exact forall₂_measK W (hM.comm ps hz ha) (hM.agree ps hz ha) _ _ _
  | frameP ps =>
      obtain ⟨hz, ha⟩ := hU
      refine Rewrites.atom trivial (isAtom_rewrite c h _ trivial) fun r => ?_
      exact forall₂_frame W (hM.comm ps hz ha) (hM.agree ps hz ha) _
  | meas q dst =>
      obtain ⟨hq, _⟩ := hU
      refine Rewrites.atom trivial (isAtom_rewrite c h _ trivial) fun r => ?_
      have hz : ZOnly c [⟨q, .z, .q⟩] := by intro f hf _ _; simp at hf; subst hf; rfl
      have ha : Avoids h [⟨q, .z, .q⟩] := by intro f hf _; simp at hf; subst hf; exact hq
      have e : [(⟨(if q = c then h else q), .z, .q⟩ : PFactorS)]
          = [(⟨q, .z, .q⟩ : PFactorS)].map (rwFactor c h) := by
        by_cases hqc : q = c <;> simp [rwFactor, hqc]
      show List.Forall₂ (KRel W) (measK (axis ctx [⟨q, .z, .q⟩]) .c (ctx.index dst) r)
        (measK (axis ctx [⟨(if q = c then h else q), .z, .q⟩]) .c (ctx.index dst) r)
      rw [e]
      exact forall₂_measK W (hM.comm _ hz ha) (hM.agree _ hz ha) _ _ _
  | embed off b _ => exact hU.elim
  | ite pr a b _ _ => exact hU.elim
  | forRange v lo hi b _ => exact hU.elim
  | forRangeH v lo hi b _ => exact hU.elim
  | forRangeDown v hi b _ => exact hU.elim
  | gate g =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | rot r =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | call nm args m =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | prepMagic sp dst =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | ppmRot neg ps e m al ah cl cH =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | frameC r =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | parityC v n src q dst =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | prepAutoCcz dst =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial

theorem leafWin_obl {W : Wires d} {axis : Context → List PFactorS → Matrix d d ℂ}
    {other : AtomK d} {ctx : Context} {c h : GExpr}
    {slot : CReg → Nat → Prop} {U : QParamPPMAST} (hU : LeafWin W other ctx c h slot U) :
    Obl slot (pauliK axis other) ctx (rewrite c h U) := by
  induction U with
  | nop => exact Obl.nop
  | app a b iha ihb => exact Obl.app (iha hU.1) (ihb hU.2)
  | cond s b ih => exact Obl.cond hU.1 (ih hU.2)
  | condNot s b ih => exact Obl.condNot hU.1 (ih hU.2)
  | measP ps dst =>
      obtain ⟨_, _, hs⟩ := hU
      exact Obl.atom (isAtom_rewrite c h _ trivial) (oblivious_measK slot _ dst.reg _ hs)
  | frameP ps =>
      exact Obl.atom (isAtom_rewrite c h _ trivial) (oblivious_frame slot _)
  | meas q dst =>
      obtain ⟨_, hs⟩ := hU
      exact Obl.atom (isAtom_rewrite c h _ trivial) (oblivious_measK slot _ .c _ hs)
  | embed off b _ => exact hU.elim
  | ite pr a b _ _ => exact hU.elim
  | forRange v lo hi b _ => exact hU.elim
  | forRangeH v lo hi b _ => exact hU.elim
  | forRangeDown v hi b _ => exact hU.elim
  | gate g => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | rot r => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | call nm args m => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | prepMagic sp dst => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | ppmRot neg ps e m al ah cl cH => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | frameC r => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | parityC v n src q dst => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | prepAutoCcz dst => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial

/-- **`stream_sound`.**  Let `U` be a window of Pauli-product measurements and frames that reads the
cold wire `c` only as `Z` and does not touch the scratch wire `h` (`LeafWin`), within the contract
of its other atoms, and that does not use the fresh records `c[x0]`, `c[x1]`, `c[x2]`.  Then

    splitZ c h ;; U[Z_c ↦ Z_h] ;; eraseZ c h

is, with the records in `FS` (which contains the three) traced out, `U` followed by the reset of `h`
to `|+⟩`: for every state and every valuation of the other records.  The semantics is the branch
semantics `Instrument.evalBody` over density matrices, whose leaves are the Pauli-product
measurements (`krausAlg_measP` is `Instrument.sourceMeasurement`) and frames. -/
theorem stream_sound {W : Wires d} {axis : Context → List PFactorS → Matrix d d ℂ}
    {other : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hM : PauliModel W axis ctx c h)
    {U : QParamPPMAST} (hU : LeafWin W other ctx c h (slotOf ctx x0 x1 x2) U)
    {FS : CReg → Nat → Prop} (hFS : ∀ reg i, slotOf ctx x0 x1 x2 reg i → FS reg i)
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg (pauliK axis other)) (krausCall (pauliK axis other)) ctx
        (.app (splitAst c h x0 x1) (.app (rewrite c h U) (eraseAst c h x2))) s) rec
      = W.reset (obs FS (evalBody (krausAlg (pauliK axis other)) (krausCall (pauliK axis other))
          ctx U s) rec) :=
  stream_sound_core (hM.pairAtoms other x0 x1 x2) (leafWin_rewrites hM hU) hFS (leafWin_obl hU) s rec

/-- **`stream_sound_call`.**  The same for a gadget call, taken through its contract: the call
`g(args) @ m` has Kraus branches that commute with the scratch pair (it reads `c` only as `Z`:
the callee's spec is `Z`-only on those wires, and it does not touch `h`), the call `g(args') @ m'`
that the pass emits agrees with it on `Z_c Z_h = +1` (the arguments name the scratch wire where
the original names `c`, and every other wire is where it was), and the emitted call does not
use the fresh records.  Then `splitZ ;; g(args') @ m' ;; eraseZ`, with the fresh records traced out,
is `g(args) @ m` followed by the reset. -/
theorem stream_sound_call {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) (name : String) (args args' : List GExpr)
    (m m' : MapExpr)
    (hspec : ∀ r, List.Forall₂ (KRel W) (K ctx (.call name args m) r) (K ctx (.call name args' m') r))
    (hobl : Oblivious (slotOf ctx x0 x1 x2) (K ctx (.call name args' m')))
    {FS : CReg → Nat → Prop} (hFS : ∀ reg i, slotOf ctx x0 x1 x2 reg i → FS reg i)
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx
        (.app (splitAst c h x0 x1) (.app (.call name args' m') (eraseAst c h x2))) s) rec
      = W.reset (obs FS (evalBody (krausAlg K) (krausCall K) ctx (.call name args m) s) rec) :=
  stream_sound_core hP
    (Rewrites.atom (p := QParamPPMAST.call name args m) (p' := QParamPPMAST.call name args' m')
      trivial trivial hspec)
    hFS (Obl.atom (p := QParamPPMAST.call name args' m') trivial hobl) s rec

end Pauli

end FormalRV.Compile.Passes.StreamZ

open FormalRV.Compile.Passes.StreamZ in
#verify_clean kraus_rel
open FormalRV.Compile.Passes.StreamZ in
#verify_clean kraus_oblivious
open FormalRV.Compile.Passes.StreamZ in
#verify_clean krausAlg_measP
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_core
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_call
