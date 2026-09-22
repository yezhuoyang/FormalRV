/-
  FormalRV.Examples.Shor.Structure — **THE STRUCTURAL COLUMN OF `FormalRV/QParamSpec/Shor.lean`.**

  Discharges `shorSpec`'s slots 1 and 2 —

    * `shor_lowers`    (slot 1, `hLow`)
    * `shor_loopsLive` (slot 2, `hLoops`, via `FormalRV.Examples.Shor.Slots.ShorElabIsGround`)

  — by the per-gadget ledger `FormalRV/QParamSpec/DJ.lean` §12.1–12.2 and
  `FormalRV/QParamSpec/MeasAdderStructure.lean` §S1–§S4 already run twice: one `*_defines` + one
  `*_elab_*` per gadget in `FormalRV.QParamSpec.Programs.shor`'s call closure, composed with
  `FormalRV.QParam.isGround_unroll{Asc,Head,Down}` and `FormalRV/QParamSpec/Norm.lean`'s `lower_*`
  introduction rules.  Nothing here evaluates `m`, `bits`, `N`, `a`, `ainv`, `rec` or `dim`.

  ## ⚠ WHY THIS MATTERS BEYOND BEING ONE SLOT

  `shor_S_holds` and `shor_A_holds` both read *"∀ C, `shorLower dim env = some C` → …"*.  A lowering
  that REFUSED at every `W`-admitted point would discharge both for free — the
  `supportsOf`/`getD` refusal-satisfiability class this repo already records once.  `shor_lowers`
  is the only obligation that excludes it, and `ShorSlots` §2.4 records the concern.  With
  `shor_lowers_holds` below, slots 3 and 4 are no longer refusal-satisfiable: the lowering EXISTS
  at every `W`-admitted point, and it does at least one operation.

  ## ⚠ THE THREE THINGS THAT ARE NEW HERE RELATIVE TO THE TWO PRIOR RUNS

  1. **TWENTY-FIVE gadgets, and `FormalRV.QParam.ground_of_elab` discharges NONE of them whole.**
     That theorem wants `hasCall = false`; Shor's tree is call-dense (`adder` calls `majChain`
     calls `MAJ`, six levels down from `modMulMCP`), so every level is the structural walk.
  2. **ALL THREE loop constructors occur** — `forRange` (eight gadgets: `nparH`, `qftInv` ×3,
     `measurePhase`, `prepConst`, `prepMasked`, `swapAccMult`, `revRegSwap`, `modMulConst`, plus
     the program's own modexp loop), `forRangeH` (`majChain`) and `forRangeDown` (`majChainInv`,
     `umaChainRev`).  `unrollHead` re-indexes its cell family at each peel and `downFrom` has no
     seed-independent peel, so the three need three different inductions; they are
     `GA_unrollAsc` / `GA_unrollHead` / `GA_downFrom` below.
  3. ★★★ **THE MODEXP LOOP NEEDS A *BOUNDED* UNROLLING RULE, AND THAT IS NOT A CONVENIENCE.**
     `Norm.lean`'s `lower_unrollAsc` asks the cell to lower at EVERY `k`.  That hypothesis is not
     available for Shor's modexp cell: the cell is `ctrl j (embed m B)`, the ONLY control rule in
     the tree (`Norm.lean`'s `lower_ctrl_of_fresh`, and `FormalRV.Examples.Shor.Slots.ctrl_embed_lowers` on top of
     it) has a FRESHNESS side condition, and freshness fails at `k = m` — `B`'s lowest wire is
     `encodeAdapter`'s `revRegSwap(bits, 0, …)`, i.e. local `0`, i.e. absolute `m`, which is the
     control wire itself.  `lower_unrollAsc_lt` (§0.2) is the bounded form, and the bound `k < m`
     is `W4`'s own content (`Shor.lean` §3: *"the modexp control is wire `j < m` and the body sits
     at offset `m`"*).

     ⚠ **WHAT IS AND IS NOT CHECKED HERE.**  That the ∀-`k` form is UNUSABLE is a fact about the
     available rules and is what this file demonstrates by needing the bounded one.  That it is
     also FALSE — that `Circ.toBaseCom` really returns `none` at `k = m` on this cell — is NOT
     compiled here: `Circ.toBaseCom` is `noncomputable`, so there is no `rfl` route, and the
     support argument through the whole compiled multiplier was not done.  The MECHANISM is
     recorded on a two-gate witness by `Norm.lean`'s `comReady_does_not_imply_lowering`
     (`ctrl q (X q)` passes every syntactic guard and the lowering refuses it); do not read the
     paragraph above as a compiled refutation at Shor's own cell.

  ## ⚠ THE FUEL IS A SHAPE, AND THE BOUND PROVED HERE IS **NOT** THE MEASURED FLOOR

  `shorProg_elab_isGround` is proved at `f + 31`, composed from the per-gadget budgets
  (`1 + depth(body)` for a leaf, `1 + structure` for a caller).  The MEASURED floor is `29`
  (`#eval` at `bits ≥ 3`), so the proved bound carries `2` of slack and this file does not claim
  otherwise.  What matters for the slots is that `shorFuel = 64 = 33 + 31` clears it, so every
  statement below is about the object `shor_S`, `shor_A` and `shor_N_moves` are about, and
  `shorProg_elab_is_not_ground_at_28` is the attributable negative control that fuel is
  load-bearing at all (`FormalRV.QParam.elab_fuel_zero`: under-fuelling is SILENT).
-/
import FormalRV.Examples.Shor.Slots
import FormalRV.QParamSpec.Core.Ledger
import FormalRV.QParam.GateLangLemmas
open FormalRV.Examples.Shor.Spec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.Shor.Structure

open FormalRV.QParamSpec
open FormalRV.Examples.Shor.Slots
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt isGround unitaryFrag)

-- ⚠ A `theorem SENTINEL : (1:Nat) = 2 := rfl` sat in the scratch copy of this file for every
-- verification run and ERRORED every time; it is absent only so the shipped file is EXIT=0.

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §0. THE SPELLING HELPERS, THE PLACEMENT LEMMA, AND THE BOUNDED UNROLLING RULE

⚠ `v`, `n0`–`n2`, `gcall`, `ctrlIdx`, `targIdx` are `private def`s of
`FormalRV.Shor.Program.Gadgets`, so the gadget bodies below cannot NAME them.  These are the same
definitions re-declared, which keeps §1 readable and keeps every `_defines` a `rfl`. -/

def v (s : String) : GExpr := GExpr.var s
def n0 : GExpr := GExpr.lit 0
def n1 : GExpr := GExpr.lit 1
def n2 : GExpr := GExpr.lit 2
/-- A gadget call AT THE IDENTITY PLACEMENT. -/
def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
/-- `mult_control_idx bits j = 2 + (2·bits + 1) + j`. -/
def ctrlIdx (bits j : GExpr) : GExpr := GExpr.add (GExpr.add n2 (GExpr.add (GExpr.mul n2 bits) n1)) j
/-- `modmult_target_idx i = 2 + 2·i + 1`. -/
def targIdx (i : GExpr) : GExpr := GExpr.add (GExpr.add n2 (GExpr.mul n2 i)) n1

/-! ### §0.1 ⚠ THE IDENTITY PLACEMENT SURVIVES SUBSTITUTION

`FormalRV.QParam.elab_call_idM`'s hypothesis is `m.isId = true`.  Inside a gadget BODY the call's
map has been through `MapExpr.subst`, and `(MapExpr.subst σ MapExpr.idM).isId = true` is NOT `rfl`
at a symbolic `σ` — `MapExpr.subst` rewrites `.gen (.var "#i")` through `σ` with `#i` filtered out,
and the filter is what has to be reasoned about.  Both prior runs sidestepped this by pinning the
argument lists so `σ` computed; at Shor's twenty-five gadgets that is not affordable, so the fact
is proved once, ∀ `σ`. -/

theorem find?_filter_idx : ∀ σ : List (String × GExpr),
    ((σ.filter (fun p => p.1 != idxVar)).find? (fun p => p.1 == idxVar)) = none := by
  intro σ
  induction σ with
  | nil => rfl
  | cons p ps ih =>
      by_cases h : p.1 = idxVar
      · simp [h, ih]
      · simp [h, ih]

/-- ★ **THE IDENTITY MAP IS A FIXED POINT OF PARAMETER SUBSTITUTION**, ∀ `σ`. -/
theorem subst_idM (σ : List (String × GExpr)) : MapExpr.subst σ MapExpr.idM = MapExpr.idM := by
  simp only [MapExpr.subst, MapExpr.idM, FormalRV.Symbolic.NExpr.subst, find?_filter_idx σ]

theorem subst_idM_isId (σ : List (String × GExpr)) :
    (MapExpr.subst σ MapExpr.idM).isId = true := by rw [subst_idM]; rfl

/-! ### §0.2 ★★★ THE BOUNDED UNROLLING RULE — see the header, point 3 -/

/-- **THE ELABORATED ASCENDING LOOP LOWERS WHEN EVERY CELL *BELOW THE TRIP COUNT* DOES.**

    ⚠ `Norm.lean`'s `lower_unrollAsc` asks for `∀ k`, which is FALSE of Shor's modexp loop: at
    `k ≥ m` the control wire `j = k` lies inside the body placed at offset `m`, and
    `Com.control?` correctly refuses.  `unrollAsc g n` only ever applies `g` at `k < n`, so this
    is the rule the program actually satisfies. -/
theorem lower_unrollAsc_lt {dim : Nat} (aenv : ArrEnv) {g : Nat → Circ} {env : VarEnv} {off : Nat} :
    ∀ n : Nat, (∀ k, k < n → ((g k).toBaseCom aenv dim env off).isSome = true) →
      ((FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off).isSome = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hg
      rw [FormalRV.QParam.unrollAsc_succ]
      exact lower_seq aenv (ih (fun k hk => hg k (by omega))) (hg n (by omega))

/-! ### §0.3 THE `0 < comOps` PLUMBING

⚠ `0 < comOps` is not decoration: a lowering that was `cskip`, or a `useq` chain of `cskip`s,
satisfies `= some C` and proves nothing (`Norm.lean:78`). -/

theorem lower_seq_ops_left {dim : Nat} {aenv : ArrEnv} {a b : Circ} {env : VarEnv} {off : Nat}
    (ha : ∃ Ca : BaseCom dim, a.toBaseCom aenv dim env off = some Ca ∧ 0 < comOps Ca)
    (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ∃ C : BaseCom dim, (a ⨾ b).toBaseCom aenv dim env off = some C ∧ 0 < comOps C := by
  obtain ⟨Ca, ha', hpos⟩ := ha
  obtain ⟨Cb, hb'⟩ := Option.isSome_iff_exists.mp hb
  refine ⟨_, lower_seq_eq aenv ha' hb', ?_⟩
  simp only [comOps]
  omega

theorem lower_seq_ops_right {dim : Nat} {aenv : ArrEnv} {a b : Circ} {env : VarEnv} {off : Nat}
    (ha : (a.toBaseCom aenv dim env off).isSome = true)
    (hb : ∃ Cb : BaseCom dim, b.toBaseCom aenv dim env off = some Cb ∧ 0 < comOps Cb) :
    ∃ C : BaseCom dim, (a ⨾ b).toBaseCom aenv dim env off = some C ∧ 0 < comOps C := by
  obtain ⟨Ca, ha'⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨Cb, hb', hpos⟩ := hb
  refine ⟨_, lower_seq_eq aenv ha' hb', ?_⟩
  simp only [comOps]
  omega

/-- An `H` leaf lowers to ONE `Com.embedU` — the named, parameter-independent witness that makes
    `0 < comOps` true rather than merely non-refuted. -/
theorem lower_H_ops {dim : Nat} (aenv : ArrEnv) (q : GExpr) (env : VarEnv) (off : Nat) :
    ∃ C : BaseCom dim, (Circ.H q).toBaseCom aenv dim env off = some C ∧ 0 < comOps C := by
  refine ⟨_, rfl, ?_⟩
  simp only [comOps]
  omega

/-- …and a NON-EMPTY ascending unrolling inherits it from its last cell. -/
theorem lower_unrollAsc_ops {dim : Nat} (aenv : ArrEnv) {g : Nat → Circ} {env : VarEnv} {off : Nat}
    (n : Nat) (hn : 0 < n)
    (hg : ∀ k, ((g k).toBaseCom aenv dim env off).isSome = true)
    (hlast : ∀ k, ∃ C : BaseCom dim, (g k).toBaseCom aenv dim env off = some C ∧ 0 < comOps C) :
    ∃ C : BaseCom dim, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off = some C
      ∧ 0 < comOps C := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  rw [FormalRV.QParam.unrollAsc_succ]
  exact lower_seq_ops_right (lower_unrollAsc aenv hg p) (hlast p)

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §1. THE BUNDLE `GA`, AND ITS INTRODUCTION RULES

★ **WHY A BUNDLE AND NOT FOUR WALKS.**  The modexp body has to satisfy FOUR predicates before
`FormalRV.Examples.Shor.Slots.ctrl_embed_lowers` fires: `isGround` (there is no `BaseCom` otherwise), `unitaryFrag`
and `ctrlFree` (both are hypotheses of `Norm.lean`'s `control?_isSome_of_fresh` — a controlled
MEASUREMENT is not a controlled unitary, and a nested control is multi-control), and `comReady`
(which with `ctrlFree` gives the lowering outright, `Norm.lean:254`).  Walking Shor's twenty-two
arithmetic gadgets four times is four times the file for no extra content; `GA` walks once.

⚠ `GA` is NOT available for `measurePhase` — that gadget MEASURES, so `unitaryFrag` is `false` by
construction.  §3 handles it with the two facts it can have (`isGround`, and the lowering by
`Norm.lean`'s introduction rules), which is all the top level needs of it: `measurePhase` is not
under a control. -/

/-- **THE FOUR PREDICATES A CONTROLLED BODY OWES.** -/
def GA (c : Circ) : Prop :=
  isGround c = true ∧ unitaryFrag c = true ∧ ctrlFree c = true ∧ c.comReady = true

theorem GA_skip : GA Circ.skip := ⟨rfl, rfl, rfl, rfl⟩
theorem GA_X (q : Nat) : GA (Circ.X (.lit q)) := ⟨rfl, rfl, rfl, rfl⟩
theorem GA_H (q : Nat) : GA (Circ.H (.lit q)) := ⟨rfl, rfl, rfl, rfl⟩
theorem GA_CX (a b : Nat) : GA (Circ.CX (.lit a) (.lit b)) := ⟨rfl, rfl, rfl, rfl⟩
theorem GA_CCX (a b c : Nat) : GA (Circ.CCX (.lit a) (.lit b) (.lit c)) := ⟨rfl, rfl, rfl, rfl⟩

/-- ★ The controlled PHASE is admitted, and that is `ctrlFree`'s repaired arm: `Circ.toBaseCom`
    has a DEDICATED `CRz` arm that never consults `Com.control?`, so `qftInv`'s rungs are inside
    the fragment even though they are `.ctrl` nodes. -/
theorem GA_ctrlRz (q t k : Nat) : GA (Circ.ctrl (.lit q) (Circ.Rz (.lit t) (.lit k))) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem GA_seq {a b : Circ} (ha : GA a) (hb : GA b) : GA (a ⨾ b) :=
  ⟨by simp [FormalRV.QParam.isGround, ha.1, hb.1],
   by simp [FormalRV.QParam.unitaryFrag, ha.2.1, hb.2.1],
   by simp [ctrlFree, ha.2.2.1, hb.2.2.1],
   by simp [Circ.comReady, ha.2.2.2, hb.2.2.2]⟩

theorem GA_embed {o : Nat} {b : Circ} (hb : GA b) : GA (Circ.embed (.lit o) b) :=
  ⟨by simp [FormalRV.QParam.isGround, hb.1, FormalRV.QParam.isLitE],
   by simp [FormalRV.QParam.unitaryFrag, hb.2.1],
   by simp [ctrlFree, hb.2.2.1],
   by simp [Circ.comReady, hb.2.2.2]⟩

/-- A compile-time branch is in the fragment when both arms are.  Generic in the (decidable)
    predicate: the branch is never evaluated, so this is what keeps §2 ∀-parametric. -/
theorem GA_ite {p : Prop} [Decidable p] {a b : Circ} (ha : GA a) (hb : GA b) :
    GA (if p then a else b) := by
  by_cases h : p
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

/-- ★ Shor's gate-admissibility column as an instance of the ONE traversal — see
    `FormalRV/QParamSpec/Core/Ledger.lean`. -/
def GALedger : FormalRV.QParamSpec.Core.Ledger Unit :=
  FormalRV.QParamSpec.Core.Ledger.ofProp GA GA_skip (fun ha hb => GA_seq ha hb)

theorem GA_unrollAsc {g : Nat → Circ} (hg : ∀ k, GA (g k)) (n : Nat) :
    GA (FormalRV.QParam.unrollAsc g n) :=
  GALedger.unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl) n (fun k _ => hg k)

/-- ⚠ Generalised over the cell family: `unrollHead` peels at the FRONT and re-indexes. -/
theorem GA_unrollHead : ∀ (n : Nat) (g : Nat → Circ), (∀ k, GA (g k)) →
    GA (FormalRV.QParam.unrollHead g n) := by
  intro n
  induction n with
  | zero => intro _ _; exact GA_skip
  | succ n ih =>
      intro g hg
      rw [FormalRV.QParam.unrollHead_succ]
      exact GA_seq (hg 0) (ih _ (fun k => hg (k + 1)))

/-- ⚠ Generalised over the SEED: the descending shape has no seed-independent peel rule. -/
theorem GA_downFrom : ∀ (n : Nat) (g : Nat → Circ) (seed : Circ), (∀ k, GA (g k)) → GA seed →
    GA (FormalRV.QParam.downFrom g seed n) := by
  intro n
  induction n with
  | zero => intro _ _ _ hs; exact hs
  | succ n ih =>
      intro g seed hg hs
      rw [FormalRV.QParam.downFrom_succ]
      exact ih g _ hg (GA_seq hs (hg n))

theorem GA_unrollDown (g : Nat → Circ) (n : Nat) (hg : ∀ k, GA (g k)) :
    GA (FormalRV.QParam.unrollDown g n) := GA_downFrom n g Circ.skip hg GA_skip

/-- ★ **THE FRAGMENT LOWERS.**  `comReady && ctrlFree` is exactly `Norm.lean`'s totality
    hypothesis, so a `GA` term needs no separate lowering walk. -/
theorem GA_lowers {dim : Nat} (aenv : ArrEnv) {c : Circ} (h : GA c) (env : VarEnv) (off : Nat) :
    (c.toBaseCom aenv dim env off).isSome = true :=
  toBaseCom_isSome_of_comReady_ctrlFree aenv c h.2.2.2 h.2.2.1 env off

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §2. THE LEDGER — TWENTY-FIVE GADGETS, `_defines` + `_elab_GA`

⚠ `GadgetDef` carries `doc : String`, so a `genv.find nm = some ⟨…⟩` equation is prose-sensitive
and a docstring edit breaks the build.  The `∃ d, find = some d ∧ d.params = … ∧ d.body = …` shape
(`DJ.lean:930`) is the one to use, and this is it.  ★ Each `_defines` is `⟨_, rfl, rfl, rfl⟩`
against `shorGenv = FormalRV.QParamSpec.GadgetLibrary.fullEnv`, so if a gadget body is edited, THIS FILE BREAKS —
which is the point of transcribing them.

⚠ THE FUEL BUDGETS COMPOSE: leaves `4`, chains `6`, `adder 8`, `condAdd 11`, `cAddModN 17`,
`modMulConst 19`, `modMulInPlace 22`, `modMulMCP 26`, and the program `31`. -/

/-! ### §2.1 THE CUCCARO CELLS AND THE THREE-CNOT SWAPS -/

theorem MAJ_defines :
    ∃ d : GadgetDef, shorGenv.find "MAJ" = some d
      ∧ d.params = ["a","b","c"]
      ∧ d.body = (Circ.CX (v "c") (v "b") ⨾ Circ.CX (v "c") (v "a")
                    ⨾ Circ.CCX (v "a") (v "b") (v "c")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem MAJ_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 4) env (Circ.call "MAJ" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := MAJ_defines
  show GA (elabAt shorGenv aenv (f + 3 + 1) env (Circ.call "MAJ" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 3) env hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX, FormalRV.QParam.elab_CCX]
  exact GA_seq (GA_CX _ _) (GA_seq (GA_CX _ _) (GA_CCX _ _ _))

theorem UMA_defines :
    ∃ d : GadgetDef, shorGenv.find "UMA" = some d
      ∧ d.params = ["a","b","c"]
      ∧ d.body = (Circ.CCX (v "a") (v "b") (v "c") ⨾ Circ.CX (v "c") (v "a")
                    ⨾ Circ.CX (v "a") (v "b")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem UMA_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 4) env (Circ.call "UMA" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := UMA_defines
  show GA (elabAt shorGenv aenv (f + 3 + 1) env (Circ.call "UMA" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 3) env hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX, FormalRV.QParam.elab_CCX]
  exact GA_seq (GA_CCX _ _ _) (GA_seq (GA_CX _ _) (GA_CX _ _))

theorem MAJinv_defines :
    ∃ d : GadgetDef, shorGenv.find "MAJinv" = some d
      ∧ d.params = ["a","b","c"]
      ∧ d.body = (Circ.CCX (v "a") (v "b") (v "c") ⨾ Circ.CX (v "c") (v "a")
                    ⨾ Circ.CX (v "c") (v "b")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem MAJinv_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 4) env (Circ.call "MAJinv" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := MAJinv_defines
  show GA (elabAt shorGenv aenv (f + 3 + 1) env (Circ.call "MAJinv" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 3) env hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX, FormalRV.QParam.elab_CCX]
  exact GA_seq (GA_CCX _ _ _) (GA_seq (GA_CX _ _) (GA_CX _ _))

theorem qubitSwap_defines :
    ∃ d : GadgetDef, shorGenv.find "qubitSwap" = some d
      ∧ d.params = ["a","b"]
      ∧ d.body = (Circ.CX (v "a") (v "b") ⨾ Circ.CX (v "b") (v "a")
                    ⨾ Circ.CX (v "a") (v "b")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qubitSwap_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 4) env (Circ.call "qubitSwap" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := qubitSwap_defines
  show GA (elabAt shorGenv aenv (f + 3 + 1) env (Circ.call "qubitSwap" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 3) env hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX]
  exact GA_seq (GA_CX _ _) (GA_seq (GA_CX _ _) (GA_CX _ _))

/-- ⚠ `swapW` is `FormalRV.QParamSpec.Oracles`'s, `qubitSwap` is `Gadgets`'s, and they are DIFFERENT ENTRIES
    of `shorGenv` with the same body.  Both are reachable from `FormalRV.QParamSpec.Programs.shor`
    (`swapW` through `qftInv`'s bit reversal, `qubitSwap` through `revRegSwap`/`swapAccMult`), so
    both are in the ledger; the duplication is the environment's, not this file's. -/
theorem swapW_defines :
    ∃ d : GadgetDef, shorGenv.find "swapW" = some d
      ∧ d.params = ["a","b"]
      ∧ d.body = (Circ.CX (v "a") (v "b") ⨾ Circ.CX (v "b") (v "a")
                    ⨾ Circ.CX (v "a") (v "b")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem swapW_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 4) env (Circ.call "swapW" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := swapW_defines
  show GA (elabAt shorGenv aenv (f + 3 + 1) env (Circ.call "swapW" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 3) env hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX]
  exact GA_seq (GA_CX _ _) (GA_seq (GA_CX _ _) (GA_CX _ _))

/-! ### §2.2 THE THREE RIPPLE CHAINS — one per loop constructor -/

theorem majChain_defines :
    ∃ d : GadgetDef, shorGenv.find "majChain" = some d
      ∧ d.params = ["n","q"]
      ∧ d.body = Circ.forRangeH "k" n0 (v "n")
          (gc "MAJ" [ GExpr.add (v "q") (GExpr.mul n2 (v "k"))
                    , GExpr.add (GExpr.add (v "q") (GExpr.mul n2 (v "k"))) n1
                    , GExpr.add (GExpr.add (v "q") (GExpr.mul n2 (v "k"))) n2 ]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem majChain_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 6) env (Circ.call "majChain" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := majChain_defines
  show GA (elabAt shorGenv aenv (f + 5 + 1) env (Circ.call "majChain" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 5) env hfind args hm, hbody,
    show f + 5 = f+4+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRangeH]
  exact GA_unrollHead _ _ (fun _ => MAJ_elab_GA aenv _ f _ _ (subst_idM_isId _))

theorem majChainInv_defines :
    ∃ d : GadgetDef, shorGenv.find "majChainInv" = some d
      ∧ d.params = ["n","q"]
      ∧ d.body = Circ.forRangeDown "k" (v "n")
          (gc "MAJinv" [ GExpr.add (v "q") (GExpr.mul n2 (v "k"))
                       , GExpr.add (GExpr.add (v "q") (GExpr.mul n2 (v "k"))) n1
                       , GExpr.add (GExpr.add (v "q") (GExpr.mul n2 (v "k"))) n2 ]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem majChainInv_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 6) env (Circ.call "majChainInv" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := majChainInv_defines
  show GA (elabAt shorGenv aenv (f + 5 + 1) env (Circ.call "majChainInv" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 5) env hfind args hm, hbody,
    show f + 5 = f+4+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRangeDown]
  exact GA_unrollDown _ _ (fun _ => MAJinv_elab_GA aenv _ f _ _ (subst_idM_isId _))

theorem umaChainRev_defines :
    ∃ d : GadgetDef, shorGenv.find "umaChainRev" = some d
      ∧ d.params = ["n","q"]
      ∧ d.body = Circ.forRangeDown "k" (v "n")
          (gc "UMA" [ GExpr.add (v "q") (GExpr.mul n2 (v "k"))
                    , GExpr.add (GExpr.add (v "q") (GExpr.mul n2 (v "k"))) n1
                    , GExpr.add (GExpr.add (v "q") (GExpr.mul n2 (v "k"))) n2 ]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem umaChainRev_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 6) env (Circ.call "umaChainRev" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := umaChainRev_defines
  show GA (elabAt shorGenv aenv (f + 5 + 1) env (Circ.call "umaChainRev" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 5) env hfind args hm, hbody,
    show f + 5 = f+4+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRangeDown]
  exact GA_unrollDown _ _ (fun _ => UMA_elab_GA aenv _ f _ _ (subst_idM_isId _))

theorem adder_defines :
    ∃ d : GadgetDef, shorGenv.find "adder" = some d
      ∧ d.params = ["n","q"]
      ∧ d.body = (gc "majChain" [v "n", v "q"] ⨾ gc "umaChainRev" [v "n", v "q"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem adder_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 8) env (Circ.call "adder" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := adder_defines
  show GA (elabAt shorGenv aenv (f + 7 + 1) env (Circ.call "adder" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 7) env hfind args hm, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq]
  exact GA_seq (majChain_elab_GA aenv env f _ _ (subst_idM_isId _))
    (umaChainRev_elab_GA aenv env f _ _ (subst_idM_isId _))

/-! ### §2.3 THE CONSTANT READS — a compile-time branch on the bits of the constant -/

theorem prepConst_defines :
    ∃ d : GadgetDef, shorGenv.find "prepConst" = some d
      ∧ d.params = ["bits","q","c"]
      ∧ d.body = Circ.forRange "b" n0 (v "bits")
          (Circ.ite (GPred.testBit (v "c") (v "b"))
            (Circ.X (GExpr.add (GExpr.add (v "q") (GExpr.mul n2 (v "b"))) n2)) Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem prepConst_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 4) env (Circ.call "prepConst" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := prepConst_defines
  show GA (elabAt shorGenv aenv (f + 3 + 1) env (Circ.call "prepConst" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 3) env hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_forRange, FormalRV.QParam.elab_ite,
    FormalRV.QParam.elab_X, FormalRV.QParam.elab_skip]
  exact GA_unrollAsc (fun _ => GA_ite (GA_X _) GA_skip) _

theorem prepMasked_defines :
    ∃ d : GadgetDef, shorGenv.find "prepMasked" = some d
      ∧ d.params = ["bits","q","c","flag"]
      ∧ d.body = Circ.forRange "b" n0 (v "bits")
          (Circ.ite (GPred.testBit (v "c") (v "b"))
            (Circ.CX (v "flag") (GExpr.add (GExpr.add (v "q") (GExpr.mul n2 (v "b"))) n2)) Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem prepMasked_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 4) env (Circ.call "prepMasked" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := prepMasked_defines
  show GA (elabAt shorGenv aenv (f + 3 + 1) env (Circ.call "prepMasked" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 3) env hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_forRange, FormalRV.QParam.elab_ite,
    FormalRV.QParam.elab_CX, FormalRV.QParam.elab_skip]
  exact GA_unrollAsc (fun _ => GA_ite (GA_CX _ _) GA_skip) _

/-! ### §2.4 THE ADD-CONSTANT FAMILY AND THE COMPARISONS -/

theorem condAdd_defines :
    ∃ d : GadgetDef, shorGenv.find "condAdd" = some d
      ∧ d.params = ["bits","q","c","flag"]
      ∧ d.body = (gc "prepMasked" [v "bits", v "q", v "c", v "flag"]
                    ⨾ gc "adder" [v "bits", v "q"]
                    ⨾ gc "prepMasked" [v "bits", v "q", v "c", v "flag"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem condAdd_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 11) env (Circ.call "condAdd" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := condAdd_defines
  show GA (elabAt shorGenv aenv (f + 10 + 1) env (Circ.call "condAdd" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 10) env hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq]
  exact GA_seq (prepMasked_elab_GA aenv env (f + 5) _ _ (subst_idM_isId _))
    (GA_seq (adder_elab_GA aenv env f _ _ (subst_idM_isId _))
      (prepMasked_elab_GA aenv env (f + 4) _ _ (subst_idM_isId _)))

theorem condSub_defines :
    ∃ d : GadgetDef, shorGenv.find "condSub" = some d
      ∧ d.params = ["bits","q","N","flag"]
      ∧ d.body = gc "condAdd" [v "bits", v "q", GExpr.sub (GExpr.pow n2 (v "bits")) (v "N"), v "flag"] :=
  ⟨_, rfl, rfl, rfl⟩

theorem condSub_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 12) env (Circ.call "condSub" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := condSub_defines
  show GA (elabAt shorGenv aenv (f + 11 + 1) env (Circ.call "condSub" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 11) env hfind args hm, hbody]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil]
  exact condAdd_elab_GA aenv env f _ _ (subst_idM_isId _)

theorem compareConst_defines :
    ∃ d : GadgetDef, shorGenv.find "compareConst" = some d
      ∧ d.params = ["bits","q","N","flag"]
      ∧ d.body = (gc "prepConst" [v "bits", v "q", GExpr.sub (GExpr.pow n2 (v "bits")) (v "N")]
                    ⨾ gc "majChain" [v "bits", v "q"]
                    ⨾ Circ.CX (GExpr.add (v "q") (GExpr.mul n2 (v "bits"))) (v "flag")
                    ⨾ gc "majChainInv" [v "bits", v "q"]
                    ⨾ gc "prepConst" [v "bits", v "q", GExpr.sub (GExpr.pow n2 (v "bits")) (v "N")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem compareConst_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 11) env (Circ.call "compareConst" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := compareConst_defines
  show GA (elabAt shorGenv aenv (f + 10 + 1) env (Circ.call "compareConst" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 10) env hfind args hm, hbody,
    show f + 10 = f+6+1+1+1+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_CX]
  exact GA_seq (prepConst_elab_GA aenv env (f + 5) _ _ (subst_idM_isId _))
    (GA_seq (majChain_elab_GA aenv env (f + 2) _ _ (subst_idM_isId _))
      (GA_seq (GA_CX _ _)
        (GA_seq (majChainInv_elab_GA aenv env f _ _ (subst_idM_isId _))
          (prepConst_elab_GA aenv env (f + 2) _ _ (subst_idM_isId _)))))

theorem ctrlCompare_defines :
    ∃ d : GadgetDef, shorGenv.find "ctrlCompare" = some d
      ∧ d.params = ["bits","q","c","ctrl","flag"]
      ∧ d.body = (gc "prepMasked" [v "bits", v "q", GExpr.sub (GExpr.pow n2 (v "bits")) (v "c"), v "ctrl"]
                    ⨾ gc "majChain" [v "bits", v "q"]
                    ⨾ Circ.CX (GExpr.add (v "q") (GExpr.mul n2 (v "bits"))) (v "flag")
                    ⨾ gc "majChainInv" [v "bits", v "q"]
                    ⨾ gc "prepMasked" [v "bits", v "q", GExpr.sub (GExpr.pow n2 (v "bits")) (v "c"),
                          v "ctrl"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem ctrlCompare_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 11) env (Circ.call "ctrlCompare" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := ctrlCompare_defines
  show GA (elabAt shorGenv aenv (f + 10 + 1) env (Circ.call "ctrlCompare" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 10) env hfind args hm, hbody,
    show f + 10 = f+6+1+1+1+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_CX]
  exact GA_seq (prepMasked_elab_GA aenv env (f + 5) _ _ (subst_idM_isId _))
    (GA_seq (majChain_elab_GA aenv env (f + 2) _ _ (subst_idM_isId _))
      (GA_seq (GA_CX _ _)
        (GA_seq (majChainInv_elab_GA aenv env f _ _ (subst_idM_isId _))
          (prepMasked_elab_GA aenv env (f + 2) _ _ (subst_idM_isId _)))))

/-! ### §2.5 THE MOD-REDUCTION CORE

⚠ `cAddModN` opens with `ite (isZero c) skip …` — the ZERO-CONSTANT GUARD that `Shor.lean` §6
records as the reason `R_depth` was FALSE without `W3`.  It is a compile-time branch, so `GA_ite`
takes BOTH arms and this proof never learns whether `c = 0`; the guard is a fact about the
program's WIRES, not about whether it lowers. -/

theorem cAddModN_defines :
    ∃ d : GadgetDef, shorGenv.find "cAddModN" = some d
      ∧ d.params = ["bits","q","N","c","ctrl","flag"]
      ∧ d.body = Circ.ite (GPred.isZero (v "c")) Circ.skip
          ( gc "condAdd"      [v "bits", v "q", v "c", v "ctrl"]
            ⨾ gc "compareConst" [v "bits", v "q", v "N", v "flag"]
            ⨾ gc "condSub"      [v "bits", v "q", v "N", v "flag"]
            ⨾ gc "ctrlCompare"  [v "bits", v "q", v "c", v "ctrl", v "flag"]
            ⨾ Circ.CX (v "ctrl") (v "flag") ) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cAddModN_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 17) env (Circ.call "cAddModN" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := cAddModN_defines
  show GA (elabAt shorGenv aenv (f + 16 + 1) env (Circ.call "cAddModN" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 16) env hfind args hm, hbody,
    show f + 16 = f+10+1+1+1+1+1+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_ite,
    FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX, FormalRV.QParam.elab_skip]
  refine GA_ite GA_skip ?_
  exact GA_seq (condAdd_elab_GA aenv env (f + 3) _ _ (subst_idM_isId _))
    (GA_seq (compareConst_elab_GA aenv env (f + 2) _ _ (subst_idM_isId _))
      (GA_seq (condSub_elab_GA aenv env f _ _ (subst_idM_isId _))
        (GA_seq (ctrlCompare_elab_GA aenv env f _ _ (subst_idM_isId _)) (GA_CX _ _))))

/-! ### §2.6 THE SWAPS AND THE LAYOUT ADAPTERS -/

theorem swapAccMult_defines :
    ∃ d : GadgetDef, shorGenv.find "swapAccMult" = some d
      ∧ d.params = ["bits"]
      ∧ d.body = Circ.forRange "s" n0 (v "bits")
          (gc "qubitSwap" [targIdx (v "s"), ctrlIdx (v "bits") (v "s")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem swapAccMult_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 6) env (Circ.call "swapAccMult" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := swapAccMult_defines
  show GA (elabAt shorGenv aenv (f + 5 + 1) env (Circ.call "swapAccMult" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 5) env hfind args hm, hbody,
    show f + 5 = f+4+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  exact GA_unrollAsc (fun _ => qubitSwap_elab_GA aenv _ f _ _ (subst_idM_isId _)) _

theorem revRegSwap_defines :
    ∃ d : GadgetDef, shorGenv.find "revRegSwap" = some d
      ∧ d.params = ["n","oA","oB"]
      ∧ d.body = Circ.forRange "r" n0 (v "n")
          (gc "qubitSwap" [ GExpr.add (v "oA") (v "r")
                          , GExpr.add (v "oB") (GExpr.sub (GExpr.sub (v "n") n1) (v "r")) ]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem revRegSwap_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 6) env (Circ.call "revRegSwap" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := revRegSwap_defines
  show GA (elabAt shorGenv aenv (f + 5 + 1) env (Circ.call "revRegSwap" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 5) env hfind args hm, hbody,
    show f + 5 = f+4+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  exact GA_unrollAsc (fun _ => qubitSwap_elab_GA aenv _ f _ _ (subst_idM_isId _)) _

theorem encodeAdapter_defines :
    ∃ d : GadgetDef, shorGenv.find "encodeAdapter" = some d
      ∧ d.params = ["bits"]
      ∧ d.body = gc "revRegSwap" [v "bits", n0, GExpr.add (v "bits") (ctrlIdx (v "bits") n0)] :=
  ⟨_, rfl, rfl, rfl⟩

theorem encodeAdapter_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 7) env (Circ.call "encodeAdapter" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := encodeAdapter_defines
  show GA (elabAt shorGenv aenv (f + 6 + 1) env (Circ.call "encodeAdapter" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 6) env hfind args hm, hbody]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil]
  exact revRegSwap_elab_GA aenv env f _ _ (subst_idM_isId _)

/-! ### §2.7 THE MODULAR MULTIPLIER -/

theorem modMulConst_defines :
    ∃ d : GadgetDef, shorGenv.find "modMulConst" = some d
      ∧ d.params = ["bits","N","a"]
      ∧ d.body = Circ.forRange "w" n0 (v "bits")
          (gc "cAddModN"
            [ v "bits", n2, v "N"
            , GExpr.mod (GExpr.mul (v "a") (GExpr.pow n2 (v "w"))) (v "N")
            , ctrlIdx (v "bits") (v "w")
            , n1 ]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem modMulConst_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 19) env (Circ.call "modMulConst" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := modMulConst_defines
  show GA (elabAt shorGenv aenv (f + 18 + 1) env (Circ.call "modMulConst" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 18) env hfind args hm, hbody,
    show f + 18 = f+17+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  exact GA_unrollAsc (fun _ => cAddModN_elab_GA aenv _ f _ _ (subst_idM_isId _)) _

theorem modMulInPlace_defines :
    ∃ d : GadgetDef, shorGenv.find "modMulInPlace" = some d
      ∧ d.params = ["bits","N","a","ainv"]
      ∧ d.body = (gc "modMulConst" [v "bits", v "N", v "a"]
                    ⨾ gc "swapAccMult" [v "bits"]
                    ⨾ gc "modMulConst" [v "bits", v "N",
                          GExpr.mod (GExpr.sub (v "N") (v "ainv")) (v "N")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem modMulInPlace_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 22) env (Circ.call "modMulInPlace" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := modMulInPlace_defines
  show GA (elabAt shorGenv aenv (f + 21 + 1) env (Circ.call "modMulInPlace" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 21) env hfind args hm, hbody,
    show f + 21 = f+19+1+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq]
  exact GA_seq (modMulConst_elab_GA aenv env (f + 1) _ _ (subst_idM_isId _))
    (GA_seq (swapAccMult_elab_GA aenv env (f + 13) _ _ (subst_idM_isId _))
      (modMulConst_elab_GA aenv env f _ _ (subst_idM_isId _)))

/-- ★★★ **THE WHOLE MODULAR MULTIPLIER IS IN THE CONTROLLABLE FRAGMENT — ∀ `bits`, `N`, `a`,
    `ainv`, ∀ `env`, ∀ `aenv`, ∀ fuel ≥ 26.**

    This is the object `FormalRV.Examples.Shor.Slots.ctrl_embed_lowers` takes as its abstract body `B`, and its four
    conjuncts are exactly that lemma's four hypotheses.  ⚠ Nothing here evaluates `bits`: the
    eight loop nodes below it (`revRegSwap`, `swapAccMult`, `modMulConst`, `prepMasked`,
    `prepConst`, `majChain`, `majChainInv`, `umaChainRev`) are handled at ABSTRACT trip counts and
    the three compile-time `ite`s (`prepConst`, `prepMasked`, `cAddModN`'s zero-constant guard) by
    `GA_ite`, so it is a ∀-width statement and not a measurement at one size. -/
theorem modMulMCP_defines :
    ∃ d : GadgetDef, shorGenv.find "modMulMCP" = some d
      ∧ d.params = ["bits","N","a","ainv"]
      ∧ d.body = (gc "encodeAdapter" [v "bits"]
                    ⨾ Circ.embed (v "bits")
                        (gc "modMulInPlace" [v "bits", v "N", v "a", v "ainv"])
                    ⨾ gc "encodeAdapter" [v "bits"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem modMulMCP_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 26) env (Circ.call "modMulMCP" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := modMulMCP_defines
  show GA (elabAt shorGenv aenv (f + 25 + 1) env (Circ.call "modMulMCP" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 25) env hfind args hm, hbody,
    show f + 25 = f+22+1+1+1 from rfl]
  simp only [gc, Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_embed]
  exact GA_seq (encodeAdapter_elab_GA aenv env (f + 17) _ _ (subst_idM_isId _))
    (GA_seq (GA_embed (modMulInPlace_elab_GA aenv env f _ _ (subst_idM_isId _)))
      (encodeAdapter_elab_GA aenv env (f + 16) _ _ (subst_idM_isId _)))

/-! ### §2.8 THE THREE STAGES THAT WERE `prim`s IN THE FROZEN PROGRAM

⚠ `FormalRV.QParamSpec.Programs.shor` REPLACES `npar_H`, `QFTinv` and `measure_phase` by their DEFINITIONS
(`FormalRV/QParamSpec/Emit.lean:99-101`), which is what puts it on the canonical path at all: `Circ.toBaseCom`
refuses every `prim` (`Norm.lean`'s `lower_prim_never`).  These three theorems are the price and
the payoff. -/

theorem nparH_defines :
    ∃ d : GadgetDef, shorGenv.find "nparH" = some d
      ∧ d.params = ["n","base"]
      ∧ d.body = Circ.forRange "i" n0 (v "n") (Circ.H (GExpr.add (v "base") (v "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ **THE `H` BAND'S ELABORATE, AS A CLOSED FORM.**  Stronger than `GA`, and it is what the
    `0 < comOps` witness needs: `unrollAsc` of literal `H` leaves at an abstract trip count, with
    the trip count PINNED to `nE`'s value. -/
theorem nparH_elab_shape (aenv : ArrEnv) (eenv : VarEnv) (f : Nat) (nE baseE : GExpr) :
    elabAt shorGenv aenv (f + 3) eenv (Circ.call "nparH" [nE, baseE] MapExpr.idM)
      = FormalRV.QParam.unrollAsc
          (fun k => Circ.H (.lit (baseE.eval eenv aenv + k))) (nE.eval eenv aenv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := nparH_defines
  show elabAt shorGenv aenv (f + 2 + 1) eenv (Circ.call "nparH" [nE, baseE] MapExpr.idM) = _
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 2) eenv hfind [nE, baseE] rfl, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp [v, n0, Circ.substE, FormalRV.Symbolic.NExpr.subst, FormalRV.QParam.elab_forRange,
    FormalRV.QParam.elab_H, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

theorem nparH_elab_GA (aenv : ArrEnv) (eenv : VarEnv) (f : Nat) (nE baseE : GExpr) :
    GA (elabAt shorGenv aenv (f + 3) eenv (Circ.call "nparH" [nE, baseE] MapExpr.idM)) := by
  rw [nparH_elab_shape]
  exact GA_unrollAsc (fun _ => GA_H _) _

/-- ★ …and it DOES SOMETHING, as soon as the register is non-empty.  ⚠ `0 < nE` is `W1`'s
    `0 < m`, and it is the ONLY place `W` is used in the whole of `shor_lowers`. -/
theorem nparH_elab_lower_ops {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (nE baseE : GExpr) (off : Nat) (hn : 0 < nE.eval eenv aenv) :
    ∃ C : BaseCom dim,
      (elabAt shorGenv aenv (f + 3) eenv
        (Circ.call "nparH" [nE, baseE] MapExpr.idM)).toBaseCom aenv dim lenv off = some C
      ∧ 0 < comOps C := by
  rw [nparH_elab_shape]
  exact lower_unrollAsc_ops aenv _ hn (fun _ => lower_H aenv _ lenv off)
    (fun _ => lower_H_ops aenv _ lenv off)

theorem qftInv_defines :
    ∃ d : GadgetDef, shorGenv.find "qftInv" = some d
      ∧ d.params = ["n","base"]
      ∧ d.body = (Circ.forRange "i" n0 (v "n")
                    ( Circ.forRange "t" n0 (v "i")
                        (Circ.cphase (GExpr.add (v "base") (v "t")) (GExpr.add (v "base") (v "i"))
                                     (GExpr.sub (v "i") (v "t")))
                      ⨾ Circ.H (GExpr.add (v "base") (v "i")) )
                  ⨾ Circ.forRange "i" n0 (GExpr.div (v "n") n2)
                      (gc "swapW" [ GExpr.add (v "base") (v "i")
                                  , GExpr.sub (GExpr.sub (GExpr.add (v "base") (v "n")) n1) (v "i") ])) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ **THE INVERSE QFT, INCLUDING ITS BIT REVERSAL, IS IN THE FRAGMENT** — ∀ `n`, ∀ `base`,
    ∀ fuel ≥ 7.

    ⚠ The rungs are `Circ.cphase b t k = .ctrl b (.Rz t k)` — quantum CONTROLS.  They lower
    because `Circ.toBaseCom`'s DEDICATED `CRz` arm (`GateLangLower.lean:105`) precedes the general
    `.ctrl` arm and emits one `Com.embedU` unconditionally, which is precisely the arm
    `Norm.lean`'s `ctrlFree` was widened to admit.  A `ctrlFree` that refused every `.ctrl` would
    make this gadget — and therefore the whole program — unlowerable. -/
theorem qftInv_elab_GA (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    GA (elabAt shorGenv aenv (f + 7) env (Circ.call "qftInv" args m)) := by
  obtain ⟨d, hfind, _, hbody⟩ := qftInv_defines
  show GA (elabAt shorGenv aenv (f + 6 + 1) env (Circ.call "qftInv" args m))
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 6) env hfind args hm, hbody,
    show f + 6 = f+1+1+1+1+1+1 from rfl]
  simp only [gc, Circ.cphase, Circ.substE, List.map_cons, List.map_nil,
    FormalRV.QParam.elab_seq, FormalRV.QParam.elab_forRange, FormalRV.QParam.elab_ctrl,
    FormalRV.QParam.elab_Rz, FormalRV.QParam.elab_H]
  refine GA_seq (GA_unrollAsc (fun _ => GA_seq (GA_unrollAsc (fun _ => GA_ctrlRz _ _ _) _)
    (GA_H _)) _) ?_
  exact GA_unrollAsc (fun _ => swapW_elab_GA aenv _ f _ _ (subst_idM_isId _)) _

/-- ⚠ **THE RECORD BASE IS A PARAMETER, `cb`, AND THE SLOT IS `cb + i` — NOT `rec + i`.**
    `measurePhase` is a SHARED library gadget: the same entry is inlined into programs of different
    widths, so it cannot know any one program's device layout, and its own slot namespace is
    0-based.  `FormalRV.QParamSpec.Programs.shor` supplies `cb := rec + m` at the call site (`Shor.prog`:
    `measurePhase(m, 0, rec, rec+m)`), which is where the program's records sit — immediately above
    its `rec + m` qubits.  ⚠ `rec` SURVIVES as the third parameter: it is the gadget's own
    `q: rec + n` width declaration, not a record index. -/
theorem measurePhase_defines :
    ∃ d : GadgetDef, shorGenv.find "measurePhase" = some d
      ∧ d.params = ["n","base","rec","cb"]
      ∧ d.body = Circ.forRange "i" n0 (v "n")
          (Circ.mzInto (GExpr.add (v "base") (v "i")) (GExpr.add (v "cb") (v "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ **`measurePhase` IS OUTSIDE `GA` BY CONSTRUCTION** — it MEASURES, so `unitaryFrag` is
    `false` and `Norm.lean`'s `control?_isSome_of_fresh` cannot see it.  That is not a gap: the
    stage is not under a control.  The two facts the top level needs of it are proved separately,
    and this is the first. -/
theorem measurePhase_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    isGround (elabAt shorGenv aenv (f + 6) env (Circ.call "measurePhase" args m)) = true := by
  obtain ⟨d, hfind, _, hbody⟩ := measurePhase_defines
  show isGround (elabAt shorGenv aenv (f + 5 + 1) env (Circ.call "measurePhase" args m)) = true
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 5) env hfind args hm, hbody,
    show f + 5 = f+1+1+1+1+1 from rfl]
  simp only [Circ.mzInto, Circ.substE, FormalRV.QParam.elab_forRange, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
  refine FormalRV.QParam.isGround_unrollAsc (fun _ => ?_) _
  rfl

/-- …and the second: the record band LOWERS.  One `Norm.lean` introduction rule per constructor —
    `measure`, `cif`, `X` — exactly DJ's `recordBand_elab_lowers`, at Shor's parameters.

    ★ The cell is `Circ.mzInto (base+i) (cb+i)` = `measure (base+i) (cb+i) ⨾ cif (cb+i)
    (X (base+i))`, NOT the old `Circ.mzRecord`: the measurement now writes the record slot
    itself, so the `CX` copy-out leg — and with it one `seq` level of both the elaboration and
    the lowering chain — is gone.  ⚠ The slot expression is `cb + i`, the gadget's OWN 0-based
    namespace offset by the caller-supplied base; neither this proof nor the fuel budget below
    depends on which expression the caller passes for `cb`. -/
theorem measurePhase_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt shorGenv aenv (f + 6) eenv (Circ.call "measurePhase" args m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := measurePhase_defines
  show ((elabAt shorGenv aenv (f + 5 + 1) eenv
    (Circ.call "measurePhase" args m)).toBaseCom aenv dim lenv off).isSome = true
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 5) eenv hfind args hm, hbody,
    show f + 5 = f+1+1+1+1+1 from rfl]
  simp only [Circ.mzInto, Circ.substE, FormalRV.QParam.elab_forRange, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
  refine lower_unrollAsc aenv (fun _ => ?_) _
  exact lower_seq aenv (lower_measure aenv _ _ lenv off)
    (lower_cif aenv (lower_X aenv _ lenv off))

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §3. THE PROGRAM — GROUNDNESS, THE LOWERING, AND THE TWO SLOTS -/

/-- Reading a parameter through a loop binder that is NOT that parameter. -/
theorem isGround_ctrl_embed {q o : Nat} {B : Circ} (h : isGround B = true) :
    isGround (Circ.ctrl (.lit q) (Circ.embed (.lit o) B)) = true := by
  simp [FormalRV.QParam.isGround, FormalRV.QParam.isLitE, h]

/-- **★★★★★ THE WHOLE VANILLA-SHOR PROGRAM ELABORATES GROUND — ∀ `m`, `bits`, `N`, `a`, `ainv`,
    `rec`, ∀ `env`, ∀ `aenv`, ∀ fuel ≥ 31.**

    Layer 1 of `shor_lowers`: `Circ.toBaseCom` returns `none` on any surviving `.call`, `.ite`,
    `forRange*` or `.inv`, so without this there is no `BaseCom` for `shor_S`, `shor_A` or
    `shor_N_moves` to be about.  ⚠ Nothing here evaluates any parameter — the FOURTEEN loop nodes
    of the closure are handled at abstract trip counts and the three compile-time `ite`s by
    `GA_ite`, so it is a ∀-width statement and not a measurement at one size. -/
theorem shorProg_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) :
    isGround (elabAt shorGenv aenv (f + 31) env FormalRV.QParamSpec.Programs.shor) = true := by
  rw [shorModexp_is_the_body, show f + 31 = f+26+1+1+1+1+1 from rfl]
  simp only [shorModexpBody, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_forRange,
    FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_embed]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  refine ⟨(nparH_elab_GA aenv env (f + 27) _ _).1, ?_,
          (qftInv_elab_GA aenv env (f + 21) _ _ rfl).1,
          measurePhase_elab_isGround aenv env (f + 22) _ _ rfl⟩
  refine FormalRV.QParam.isGround_unrollAsc (fun _ => ?_) _
  exact isGround_ctrl_embed (modMulMCP_elab_GA aenv _ f _ _ rfl).1

/-- ★ **DISCHARGED — `FormalRV.Examples.Shor.Slots.ShorElabIsGround`.**  `shorFuel = 64 = 33 + 31`, so this is a
    statement about the object `shorLower` is defined on and not about some other fuel. -/
theorem shorElabIsGround_holds : ShorElabIsGround :=
  fun env => shorProg_elab_isGround shorAenv env 33

/-- **★★★★★ DISCHARGED — `shorSpec`'s SLOT 2, `shor_loopsLive`.**  One line, from groundness.

    ⚠⚠ AND THAT IS EXACTLY WHY THE FIELD IS VACUOUS — `Shor.lean` §8 says so in prose and
    `ShorSlots` §4.2 in code: the proof never mentions `m`, never uses `hw`, and goes through
    verbatim at `m = 0` where the elaborate is gate-free.  ★ The obligation that does the work is
    `FormalRV.Examples.Shor.Slots.shor_loopsLiveSource_holds`, on the SOURCE, where the `forRange`s still exist. -/
theorem shor_loopsLive_holds : shor_loopsLive :=
  shor_loopsLive_of_elab_isGround shorElabIsGround_holds

/-! ### §3.1 THE LOWERING

⚠ THE MODEXP CELL IS THE WHOLE DIFFICULTY, AND IT IS WHERE `W4` IS SPENT.  Every other stage is a
`GA` term (`Norm.lean:254` lowers it outright) or `measurePhase` (§2.8).  The cell is
`ctrl j (embed m B)`, and `Com.control?` refuses when `j` lies in the body's support — so the cell
lowers at `k < m` and NOT beyond, which is why §0.2's bounded rule exists. -/

/-- ★★★ **SHOR'S MODEXP LOOP LOWERS**, ∀ `dim`, ∀ `env`, ∀ fuel ≥ 26 per cell.

    ⚠ Compare `FormalRV.Examples.Shor.Slots.shor_modexp_cell_lowers`, which is the same fact at ONE pinned
    `(m, bits, N, a, ainv)` with the Boolean guards discharged by `rfl` on a closed elaborate.
    This is the ∀-parametric version: the guards come from `modMulMCP_elab_GA`, and the freshness
    side condition from the loop bound alone. -/
theorem shorModexpLoop_lowers {dim : Nat} (env : VarEnv) (f : Nat) :
    ((FormalRV.QParam.unrollAsc
        (fun k => elabAt shorGenv shorAenv (f + 28)
          (("j", (GExpr.lit 0).eval env shorAenv + k) :: env) shorModexpBody)
        ((GExpr.var "m").eval env shorAenv - (GExpr.lit 0).eval env shorAenv)).toBaseCom
      shorAenv dim env 0).isSome = true := by
  refine lower_unrollAsc_lt shorAenv _ (fun k hk => ?_)
  show ((elabAt shorGenv shorAenv (f + 26 + 1 + 1)
      (("j", (GExpr.lit 0).eval env shorAenv + k) :: env) shorModexpBody).toBaseCom
    shorAenv dim env 0).isSome = true
  simp only [shorModexpBody, FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_embed]
  refine ctrl_embed_lowers shorAenv env 0 _ _ _
    (modMulMCP_elab_GA shorAenv _ f _ _ rfl).1
    (modMulMCP_elab_GA shorAenv _ f _ _ rfl).2.1
    (modMulMCP_elab_GA shorAenv _ f _ _ rfl).2.2.1 rfl
    (lower_embed shorAenv (GA_lowers shorAenv (modMulMCP_elab_GA shorAenv _ f _ _ rfl) env _)) ?_
  -- the ONLY arithmetic input: the control is wire `j = k` and the body sits at offset `m`
  show (GExpr.var "j").eval (("j", (GExpr.lit 0).eval env shorAenv + k) :: env) shorAenv
      < (GExpr.var "m").eval (("j", (GExpr.lit 0).eval env shorAenv + k) :: env) shorAenv
  rw [eval_var_cons_ne (v := "j") (w := "m") rfl]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons_of_pos, beq_self_eq_true, Option.map_some,
    Option.getD_some]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] at hk ⊢
  omega

/-- **★★★★★ THE WHOLE VANILLA-SHOR PROGRAM LOWERS, AND DOES AT LEAST ONE OPERATION** — ∀ `dim`,
    ∀ `env`, ∀ fuel ≥ 31, at every point with `0 < m`.

    ⚠ `0 < comOps` is not decoration.  The positive witness is the LAST `H` of the `nparH` band,
    whose lowering is a single `Com.embedU` leaf; it needs `0 < m` and nothing else, and `0 < m`
    is `W1`. -/
theorem shorProg_elab_lower_ops {dim : Nat} (env : VarEnv) (f : Nat)
    (hm : 0 < (GExpr.var "m").eval env shorAenv) :
    ∃ C : BaseCom dim,
      (elabAt shorGenv shorAenv (f + 31) env FormalRV.QParamSpec.Programs.shor).toBaseCom
        shorAenv dim env 0 = some C ∧ 0 < comOps C := by
  rw [shorModexp_is_the_body, show f + 31 = f+26+1+1+1+1+1 from rfl]
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_forRange]
  refine lower_seq_ops_left
    (nparH_elab_lower_ops shorAenv env env (f + 27) _ _ 0 hm) (lower_seq shorAenv ?_ ?_)
  · exact shorModexpLoop_lowers env f
  · exact lower_seq shorAenv
      (GA_lowers shorAenv (qftInv_elab_GA shorAenv env (f + 21) _ _ rfl) env 0)
      (measurePhase_elab_lowers shorAenv env env (f + 22) _ _ rfl 0)

/-- **★★★★★★ DISCHARGED — `shorSpec`'s SLOT 1, `shor_lowers`.**  ∀ `dim`, ∀ `env`, at every
    `W`-admitted point: the elaboration of vanilla Shor lowers into the canonical IR, and the
    result does at least one operation.

    ★ WHAT IT CONSUMES FROM `W`, AND IT IS ONE CLAUSE: `W1`'s `0 < m`, twice — once for the
    `nparH` band's `0 < comOps` witness, and once (as `k < m` under the loop bound) for the modexp
    control's freshness.  `W2`–`W6` are NOT used, and saying so is part of the discharge: this
    slot is a statement about the COMPILER's domain, and the arithmetic preconditions are
    load-bearing for `S`/`A`/`R`, not for this.

    ⚠⚠ **AND IT REMOVES A REAL VACUITY.**  `shor_S_holds` and `shor_A_holds` are both guarded by
    `shorLower dim env = some C`; until this theorem existed, a lowering that refused everywhere
    would have discharged both for free (`ShorSlots` §2.4). -/
theorem shor_lowers_holds : shor_lowers := by
  intro dim env hw
  exact shorProg_elab_lower_ops (dim := dim) env 33 (shor_W_hm hw)

/-! ### §3.2 THE NEGATIVE CONTROL, AND WHAT IT IS AND IS NOT

⚠ **THE PROVED BOUND `31` IS NOT THE MEASURED FLOOR.**  `#eval` puts the floor at `29` for
`bits ≥ 3` (and lower at `bits ≤ 2`, where `prepConst`/`prepMasked` and the ripple chains are
shallower), so §3's `f + 31` carries `2` of slack — the per-gadget budgets are `1 + depth(body)`,
which over-counts wherever a caller's own `seq` nesting already covers a callee's.  This is stated
rather than papered over: the bound is SOUND and it is not tight.

★ What the control below does establish, and it is the thing that matters: fuel is LOAD-BEARING.
`FormalRV.QParam.elab_fuel_zero` makes under-elaboration SILENT — at fuel `0` elaboration is the
identity and hands back an un-inlined `call`, which `Circ.toBaseCom` then refuses with no
diagnostic.  At `28`, at a real Shor instance, the program is NOT ground; so `shorFuel = 64` is
doing work and is not decoration. -/

/-- The census point: a real Shor instance with `bits = 3`, at which the deepest path
    (`modMulMCP → modMulInPlace → modMulConst → cAddModN → condSub → condAdd → adder → majChain
    → MAJ`) exists. -/
def fuelProbeEnv : VarEnv :=
  [("m", 3), ("bits", 3), ("N", 15), ("a", 2), ("ainv", 8), ("rec", 40)]

/-- ⚠ **NEGATIVE CONTROL, AND IT IS ATTRIBUTABLE.**  At `28` the elaborate is NOT ground — a
    closed `Bool` computation, so `rfl`. -/
theorem shorProg_elab_is_not_ground_at_28 :
    isGround (elabAt shorGenv [] 28 fuelProbeEnv FormalRV.QParamSpec.Programs.shor) = false := rfl

/-- …and `29` is where it turns, at the same point.  The pair is what makes `28` a FLOOR
    observation rather than an isolated failure. -/
theorem shorProg_elab_is_ground_at_29 :
    isGround (elabAt shorGenv [] 29 fuelProbeEnv FormalRV.QParamSpec.Programs.shor) = true := rfl

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §4. THE SLOT PIN -/

/-- ★ TYPE-LEVEL PIN: this is EXACTLY `shorSpec`'s first argument, not a lookalike. -/
theorem hLow_discharged :
    ∀ (dim : Nat) (env : VarEnv), shor_W dim env →
      ∃ C : BaseCom dim, shorLower dim env = some C ∧ 0 < comOps C :=
  shor_lowers_holds

/-- ★ TYPE-LEVEL PIN: this is EXACTLY `shorSpec`'s second argument. -/
theorem hLoops_discharged :
    ∀ (dim : Nat) (env : VarEnv), shor_W dim env →
      loopsRun shorAenv env
        (elabAt shorGenv shorAenv (shorFuel env) env FormalRV.QParamSpec.Programs.shor) = true :=
  shor_loopsLive_holds

/-- **★★★★★★ `shorSpec` WITH SLOTS 1, 2 AND 8 SUPPLIED AND SLOT 3 REDUCED TO THE RAIL BRIDGE.**

    ⚠ It is still a FUNCTION and not a `GadgetSpec`: `hR` is in the argument list and
    `Shor.lean` §9a's `shor_R_holds_is_false` refutes that argument outright (`ShorSlots` §3
    corrects WHY — the guilty object is `xCtrlCost`'s DOMAIN — not WHETHER).  What the pin records
    is that FOUR of the eight are no longer a lane's problem: the eighth is a theorem, the first
    and second are theorems, and the third has become the rail bridge. -/
noncomputable def shorSpec_structuralSlotsFilled
    (hBridge : ShorRailBridge) (hA : shor_A_holds) (hR : shor_R_holds)
    (hRd : shor_R_depth_holds) (hN : shor_N_moves_holds) : GadgetSpec :=
  shorSpec_nFilled_S_via_rail shor_lowers_holds shor_loopsLive_holds hBridge hA hR hRd hN

/-- …and the pinned record still carries the exercise's own program. -/
theorem shorSpec_structuralSlotsFilled_carries_the_circuit
    (hBridge : ShorRailBridge) (hA : shor_A_holds) (hR : shor_R_holds)
    (hRd : shor_R_depth_holds) (hN : shor_N_moves_holds) :
    (shorSpec_structuralSlotsFilled hBridge hA hR hRd hN).prog = FormalRV.QParamSpec.Programs.shor := rfl

#print axioms shorProg_elab_isGround
#print axioms shorProg_elab_lower_ops
#print axioms shor_lowers_holds
#print axioms shor_loopsLive_holds

#verify_clean FormalRV.Examples.Shor.Structure.subst_idM
#verify_clean FormalRV.Examples.Shor.Structure.lower_unrollAsc_lt
#verify_clean FormalRV.Examples.Shor.Structure.lower_unrollAsc_ops
#verify_clean FormalRV.Examples.Shor.Structure.GA_lowers
#verify_clean FormalRV.Examples.Shor.Structure.MAJ_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.UMA_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.MAJinv_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.qubitSwap_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.swapW_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.majChain_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.majChainInv_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.umaChainRev_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.adder_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.prepConst_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.prepMasked_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.condAdd_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.condSub_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.compareConst_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.ctrlCompare_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.cAddModN_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.swapAccMult_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.revRegSwap_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.encodeAdapter_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.modMulConst_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.modMulInPlace_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.modMulMCP_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.nparH_elab_shape
#verify_clean FormalRV.Examples.Shor.Structure.nparH_elab_lower_ops
#verify_clean FormalRV.Examples.Shor.Structure.qftInv_elab_GA
#verify_clean FormalRV.Examples.Shor.Structure.measurePhase_elab_isGround
#verify_clean FormalRV.Examples.Shor.Structure.measurePhase_elab_lowers
#verify_clean FormalRV.Examples.Shor.Structure.shorModexpLoop_lowers
#verify_clean FormalRV.Examples.Shor.Structure.shorProg_elab_isGround
#verify_clean FormalRV.Examples.Shor.Structure.shorElabIsGround_holds
#verify_clean FormalRV.Examples.Shor.Structure.shor_loopsLive_holds
#verify_clean FormalRV.Examples.Shor.Structure.shorProg_elab_lower_ops
#verify_clean FormalRV.Examples.Shor.Structure.shor_lowers_holds
#verify_clean FormalRV.Examples.Shor.Structure.shorProg_elab_is_not_ground_at_28
#verify_clean FormalRV.Examples.Shor.Structure.shorProg_elab_is_ground_at_29
#verify_clean FormalRV.Examples.Shor.Structure.hLow_discharged
#verify_clean FormalRV.Examples.Shor.Structure.hLoops_discharged
#verify_clean FormalRV.Examples.Shor.Structure.shorSpec_structuralSlotsFilled
#verify_clean FormalRV.Examples.Shor.Structure.shorSpec_structuralSlotsFilled_carries_the_circuit

end FormalRV.Examples.Shor.Structure
