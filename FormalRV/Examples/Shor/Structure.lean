import FormalRV.Examples.Shor.Slots
import FormalRV.QParamSpec.Core.Ledger
import FormalRV.QParam.GateLangLemmas

/-!
# Structural column of vanilla Shor

This module discharges the first two slots of the vanilla Shor record: `shor_lowers_holds` (the
elaborated program lowers, with at least one operation, at every `W`-admitted point, so the `S` and
`A` slots cannot be met by a refusing lowering) and `shor_loopsLive_holds`, through
`shorElabIsGround_holds`. It walks the call closure of `FormalRV.QParamSpec.Programs.shor`, from
`MAJ` and `UMA` up to `modMulMCP`, `nparH`, `qftInv` and `measurePhase`, with one `*_defines` and
one `*_elab_GA` lemma per gadget, where `GA` bundles groundness, the unitary fragment,
control-freedom and `comReady`; the three loop constructors use `GA_unrollAsc`, `GA_unrollHead` and
`GA_downFrom`, and the modexp loop uses the bounded rule `lower_unrollAsc_lt`, because the control
rule's freshness condition holds only for trips `k < m`. Groundness is proved at fuel `f + 31`
(`shorProg_elab_isGround`), with the controls `shorProg_elab_is_not_ground_at_28` and
`shorProg_elab_is_ground_at_29`, and `shorSpec_structuralSlotsFilled` assembles the record.

## Proof structure

The ledger composes the per-gadget lemmas with `FormalRV.QParam.isGround_unrollAsc`,
`isGround_unrollHead`, `isGround_downFrom` and the `lower_*` introduction rules; nothing evaluates
`m`, `bits`, `N`, `a`, `ainv`, `rec` or `dim`. `FormalRV.QParam.ground_of_elab` discharges no gadget
whole: it needs `hasCall = false`, and Shor's tree is call-dense (`modMulMCP` reaches `MAJ` six
levels down). All three loop constructors occur: `forRange` (`nparH`, `qftInv`, `measurePhase`,
`prepConst`, `prepMasked`, `swapAccMult`, `revRegSwap`, `modMulConst` and the program's modexp
loop), `forRangeH` (`majChain`) and `forRangeDown` (`majChainInv`, `umaChainRev`). `unrollHead`
re-indexes its cell family at each peel and `downFrom` has no seed-independent peel, hence three
inductions.

## The bounded unrolling rule

`lower_unrollAsc` asks the cell to lower at every `k`. Shor's modexp cell is `ctrl j (embed m B)`,
and the only control rule, `lower_ctrl_of_fresh` (with `ctrl_embed_lowers` on top), needs the
control to be fresh in the body. That fails at `k = m`: `B`'s lowest wire is `encodeAdapter`'s
`revRegSwap(bits, 0, …)`, local `0`, absolute `m`, the control wire itself. So the ∀-`k` form is
unusable with the available rules, and `lower_unrollAsc_lt` uses the bound `k < m`, which is the
content of the layout clause W4 (the modexp control is wire `j < m` and the body sits at offset
`m`). That `Circ.toBaseCom` actually refuses Shor's cell at `k = m` is not compiled (the lowering is
noncomputable); the mechanism is compiled only on the two-gate witness
`comReady_does_not_imply_lowering` (`ctrl q (X q)`).
-/

open FormalRV.Examples.Shor.Spec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Shor.Structure

open FormalRV.QParamSpec
open FormalRV.Examples.Shor.Slots
open FormalRV.Core.Symbolic.NExpr FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.QParam (elabAt isGround unitaryFrag)

/-!
## §0. The spelling helpers, the placement lemma, and the bounded unrolling rule

`v`, `n0`–`n2`, `gcall`, `ctrlIdx`, `targIdx` are `private def`s of
`FormalRV.Shor.Program.Gadgets`, so the gadget bodies below cannot name them.  These are the same
definitions re-declared, which keeps §1 readable and keeps every `_defines` a `rfl`. -/

def v (s : String) : GExpr := GExpr.var s
def n0 : GExpr := GExpr.lit 0
def n1 : GExpr := GExpr.lit 1
def n2 : GExpr := GExpr.lit 2
/-- A gadget call at the identity placement. -/
def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
/-- `mult_control_idx bits j = 2 + (2·bits + 1) + j`. -/
def ctrlIdx (bits j : GExpr) : GExpr :=
  GExpr.add (GExpr.add n2 (GExpr.add (GExpr.mul n2 bits) n1)) j
/-- `modmult_target_idx i = 2 + 2·i + 1`. -/
def targIdx (i : GExpr) : GExpr := GExpr.add (GExpr.add n2 (GExpr.mul n2 i)) n1

/-! ### §0.1 The identity placement survives substitution

`FormalRV.QParam.elab_call_idM`'s hypothesis is `m.isId = true`.  Inside a gadget body the call's
map has been through `MapExpr.subst`, and `(MapExpr.subst σ MapExpr.idM).isId = true` is not `rfl`
at a symbolic `σ` — `MapExpr.subst` rewrites `.gen (.var "#i")` through `σ` with `#i` filtered out,
and the filter is what has to be reasoned about. `MapExpr.subst_idM` in `GateLang` proves the fact
for every `σ`. -/

/-- The identity map is a fixed point of parameter substitution (`MapExpr.subst_idM`), so it
    stays syntactically the identity. -/
theorem subst_idM_isId (σ : List (String × GExpr)) :
    (MapExpr.subst σ MapExpr.idM).isId = true := by rw [MapExpr.subst_idM]; rfl

/-! ### §0.2 The bounded unrolling rule — see the module doc -/

/-- **The elaborated ascending loop lowers when every cell *below the trip count* does.**

    `Norm.lean`'s `lower_unrollAsc` asks for `∀ k`, which is false of Shor's modexp loop: at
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

/-! ### §0.3 The `0 < comOps` plumbing

The condition is needed because a lowering that is `cskip`, or a `useq` chain of `cskip`s, also
satisfies `= some C` (`comOps` in `FormalRV/QParamSpec/LoweringDomain.lean`). -/

/-- An `H` leaf lowers to one `Com.embedU`, so its lowering has `0 < comOps`. -/
theorem lower_H_ops {dim : Nat} (aenv : ArrEnv) (q : GExpr) (env : VarEnv) (off : Nat) :
    ∃ C : BaseCom dim, (Circ.H q).toBaseCom aenv dim env off = some C ∧ 0 < comOps C := by
  refine ⟨_, rfl, ?_⟩
  simp only [comOps]
  omega

/-- A non-empty ascending unrolling has `0 < comOps` if its cells do. -/
theorem lower_unrollAsc_ops {dim : Nat} (aenv : ArrEnv) {g : Nat → Circ} {env : VarEnv} {off : Nat}
    (n : Nat) (hn : 0 < n)
    (hg : ∀ k, ((g k).toBaseCom aenv dim env off).isSome = true)
    (hlast : ∀ k, ∃ C : BaseCom dim, (g k).toBaseCom aenv dim env off = some C ∧ 0 < comOps C) :
    ∃ C : BaseCom dim, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off = some C
      ∧ 0 < comOps C := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  rw [FormalRV.QParam.unrollAsc_succ]
  exact lower_seq_ops_right (lower_unrollAsc aenv hg p) (hlast p)

/-!
## §1. The bundle `GA`, and its introduction rules

The modexp body has to satisfy four predicates before
`FormalRV.Examples.Shor.Slots.ctrl_embed_lowers` fires: `isGround` (there is no `BaseCom`
otherwise), `unitaryFrag` and `ctrlFree` (both are hypotheses of `Norm.lean`'s
`control?_isSome_of_fresh` — a controlled measurement is not a controlled unitary, and a nested
control is multi-control), and `comReady` (which with `ctrlFree` gives the lowering outright,
`toBaseCom_isSome_of_comReady_ctrlFree` in `FormalRV/QParamSpec/LoweringDomain.lean`).  `GA` bundles
the four, so that Shor's arithmetic gadgets are walked once.

`GA` is not available for `measurePhase` — that gadget measures, so `unitaryFrag` is `false` by
construction.  §3 handles it with the two facts it can have (`isGround`, and the lowering by
`Norm.lean`'s introduction rules), which is all the top level needs of it: `measurePhase` is not
under a control. -/

/-- **The four predicates a controlled body must satisfy.** -/
def GA (c : Circ) : Prop :=
  isGround c = true ∧ unitaryFrag c = true ∧ ctrlFree c = true ∧ c.comReady = true

theorem GA_skip : GA Circ.skip := ⟨rfl, rfl, rfl, rfl⟩
theorem GA_X (q : Nat) : GA (Circ.X (.lit q)) := ⟨rfl, rfl, rfl, rfl⟩
theorem GA_H (q : Nat) : GA (Circ.H (.lit q)) := ⟨rfl, rfl, rfl, rfl⟩
theorem GA_CX (a b : Nat) : GA (Circ.CX (.lit a) (.lit b)) := ⟨rfl, rfl, rfl, rfl⟩
theorem GA_CCX (a b c : Nat) : GA (Circ.CCX (.lit a) (.lit b) (.lit c)) := ⟨rfl, rfl, rfl, rfl⟩

/-- The controlled phase is in the fragment: `Circ.toBaseCom` has a dedicated `CRz` arm that never
    consults `Com.control?`, so `qftInv`'s rungs are inside the fragment even though they are
    `.ctrl` nodes. -/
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
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

/-- Shor's gate-admissibility column as an instance of the one traversal — see
    `FormalRV/QParamSpec/Core/Ledger.lean`. -/
def GALedger : FormalRV.QParamSpec.Core.Ledger Unit :=
  FormalRV.QParamSpec.Core.Ledger.ofProp GA GA_skip (fun ha hb => GA_seq ha hb)

theorem GA_unrollAsc {g : Nat → Circ} (hg : ∀ k, GA (g k)) (n : Nat) :
    GA (FormalRV.QParam.unrollAsc g n) :=
  GALedger.unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl) n (fun k _ => hg k)

/-- Generalised over the cell family: `unrollHead` peels at the front and re-indexes. -/
theorem GA_unrollHead : ∀ (n : Nat) (g : Nat → Circ), (∀ k, GA (g k)) →
    GA (FormalRV.QParam.unrollHead g n) := by
  intro n
  induction n with
  | zero => intro _ _; exact GA_skip
  | succ n ih =>
      intro g hg
      rw [FormalRV.QParam.unrollHead_succ]
      exact GA_seq (hg 0) (ih _ (fun k => hg (k + 1)))

/-- Generalised over the seed: the descending shape has no seed-independent peel rule. -/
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

/-- **The fragment lowers.**  `comReady && ctrlFree` is exactly `Norm.lean`'s totality
    hypothesis, so a `GA` term needs no separate lowering walk. -/
theorem GA_lowers {dim : Nat} (aenv : ArrEnv) {c : Circ} (h : GA c) (env : VarEnv) (off : Nat) :
    (c.toBaseCom aenv dim env off).isSome = true :=
  toBaseCom_isSome_of_comReady_ctrlFree aenv c h.2.2.2 h.2.2.1 env off

/-!
## §2. The gadgets, two theorems each

The first states the parameters and the body of a gadget in
`shorGenv = FormalRV.QParamSpec.GadgetLibrary.fullEnv`, in the shape
`∃ d, find = some d ∧ d.params = … ∧ d.body = …`. An equation `genv.find nm = some ⟨…⟩` would also
depend on the `doc : String` field of `GadgetDef`, so an edit of a docstring would break it.

The fuel budgets compose: leaves `4`, chains `6`, `adder 8`, `condAdd 11`, `cAddModN 17`,
`modMulConst 19`, `modMulInPlace 22`, `modMulMCP 26`, and the program `31`. -/

/-! ### §2.1 The Cuccaro cells and the three-CNOT swaps -/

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
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX,
    FormalRV.QParam.elab_CCX]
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
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX,
    FormalRV.QParam.elab_CCX]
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
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX,
    FormalRV.QParam.elab_CCX]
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

/-- `swapW` is `FormalRV.QParamSpec.Oracles`'s, `qubitSwap` is `Gadgets`'s, and they are different
    entries of `shorGenv` with the same body.  Both are reachable from
    `FormalRV.QParamSpec.Programs.shor` (`swapW` through `qftInv`'s bit reversal, `qubitSwap`
    through `revRegSwap`/`swapAccMult`), so both are in the ledger; the duplication is the
    environment's, not this file's. -/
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

/-! ### §2.2 The three ripple chains — one per loop constructor -/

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

/-! ### §2.3 The constant reads — a compile-time branch on the bits of the constant -/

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
            (Circ.CX (v "flag") (GExpr.add (GExpr.add (v "q") (GExpr.mul n2 (v "b"))) n2))
            Circ.skip) :=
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

/-! ### §2.4 The add-constant family and the comparisons -/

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
      ∧ d.body = gc "condAdd" [v "bits", v "q", GExpr.sub (GExpr.pow n2 (v "bits")) (v "N"),
      v "flag"] :=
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
                    ⨾ gc "prepConst" [v "bits", v "q",
                    GExpr.sub (GExpr.pow n2 (v "bits")) (v "N")]) :=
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
      ∧ d.body = (gc "prepMasked" [v "bits", v "q", GExpr.sub (GExpr.pow n2 (v "bits")) (v "c"),
      v "ctrl"] ⨾ gc "majChain" [v "bits", v "q"]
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

/-! ### §2.5 The mod-reduction core

`cAddModN` opens with `ite (isZero c) skip …` — the zero-constant guard that
`FormalRV/Examples/Shor/GadgetSpec.lean` records as the reason `R_depth` is false without `W3`.  It
is a compile-time branch, so `GA_ite` takes both arms and this proof never learns whether `c = 0`;
the guard is a fact about the program's wires, not about whether it lowers. -/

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

/-! ### §2.6 The swaps and the layout adapters -/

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

/-! ### §2.7 The modular multiplier -/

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

/-- The parameters and the body of `modMulMCP`. The theorem `modMulMCP_elab_GA` below puts the whole
    modular multiplier in the controllable fragment, for all `bits`, `N`, `a`, `ainv`, `env`, `aenv`
    and every fuel ≥ 26, and `FormalRV.Examples.Shor.Slots.ctrl_embed_lowers` takes it as its body
    `B`.  Nothing here evaluates `bits`: the eight loop nodes below it (`revRegSwap`, `swapAccMult`,
    `modMulConst`, `prepMasked`, `prepConst`, `majChain`, `majChainInv`, `umaChainRev`) are handled
    at abstract trip counts and the three compile-time `ite`s (`prepConst`, `prepMasked`,
    `cAddModN`'s zero-constant guard) by `GA_ite`, so the statement holds at every width. -/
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

/-! ### §2.8 The three stages that were `prim`s in the frozen program

`FormalRV.QParamSpec.Programs.shor` replaces `npar_H`, `QFTinv` and `measure_phase` by their
definitions. The replacement is needed because `Circ.toBaseCom` refuses every `prim`
(`lower_prim_never`). -/

theorem nparH_defines :
    ∃ d : GadgetDef, shorGenv.find "nparH" = some d
      ∧ d.params = ["n","base"]
      ∧ d.body = Circ.forRange "i" n0 (v "n") (Circ.H (GExpr.add (v "base") (v "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- **The `H` band's elaborate, as a closed form.**  Stronger than `GA`, and it is what the
    `0 < comOps` witness needs: `unrollAsc` of literal `H` leaves at an abstract trip count, with
    the trip count pinned to `nE`'s value. -/
theorem nparH_elab_shape (aenv : ArrEnv) (eenv : VarEnv) (f : Nat) (nE baseE : GExpr) :
    elabAt shorGenv aenv (f + 3) eenv (Circ.call "nparH" [nE, baseE] MapExpr.idM)
      = FormalRV.QParam.unrollAsc
          (fun k => Circ.H (.lit (baseE.eval eenv aenv + k))) (nE.eval eenv aenv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := nparH_defines
  show elabAt shorGenv aenv (f + 2 + 1) eenv (Circ.call "nparH" [nE, baseE] MapExpr.idM) = _
  rw [FormalRV.QParam.elab_call_idM shorGenv aenv (f + 2) eenv hfind [nE, baseE] rfl,
    hparams, hbody, show f + 2 = f+1+1 from rfl]
  simp [v, n0, Circ.substE, FormalRV.Core.Symbolic.NExpr.subst, FormalRV.QParam.elab_forRange,
    FormalRV.QParam.elab_H, nexpr_eval]

theorem nparH_elab_GA (aenv : ArrEnv) (eenv : VarEnv) (f : Nat) (nE baseE : GExpr) :
    GA (elabAt shorGenv aenv (f + 3) eenv (Circ.call "nparH" [nE, baseE] MapExpr.idM)) := by
  rw [nparH_elab_shape]
  exact GA_unrollAsc (fun _ => GA_H _) _

/-- The `nparH` band lowers with at least one operation when the register is not empty. `0 < nE` is
`W1`'s `0 < m`, the only clause of `W` that `shor_lowers` uses. -/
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
                                  , GExpr.sub (GExpr.sub (GExpr.add (v "base") (v "n")) n1)
                                  (v "i") ])) :=
  ⟨_, rfl, rfl, rfl⟩

/-- **The inverse QFT, including its bit reversal, is in the fragment** — ∀ `n`, ∀ `base`,
    ∀ fuel ≥ 7.

    The rungs are `Circ.cphase b t k = .ctrl b (.Rz t k)` — quantum controls.  They lower
    because `Circ.toBaseCom`'s dedicated `CRz` arm (`FormalRV/Shor/Program/GateLangLower.lean`)
    precedes the general `.ctrl` arm and emits one `Com.embedU` unconditionally, and `ctrlFree`
    admits that arm. -/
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

/-- **The record base is a parameter, `cb`, and the slot is `cb + i` — not `rec + i`.**
    `measurePhase` is a shared library gadget: the same entry is inlined into programs of different
    widths, so it cannot know any one program's device layout, and its own slot namespace is
    0-based.  `FormalRV.QParamSpec.Programs.shor` supplies `cb := rec + m` at the call site
    (`ShorLegacy.prog`: `measurePhase(m, 0, rec, rec+m)`), which is where the program's records sit
    — immediately above its `rec + m` qubits.  `rec` survives as the third parameter: it is the
    gadget's own `q: rec + n` width declaration, not a record index. -/
theorem measurePhase_defines :
    ∃ d : GadgetDef, shorGenv.find "measurePhase" = some d
      ∧ d.params = ["n","base","rec","cb"]
      ∧ d.body = Circ.forRange "i" n0 (v "n")
          (Circ.mzInto (GExpr.add (v "base") (v "i")) (GExpr.add (v "cb") (v "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- **`measurePhase` is outside `GA` by construction** — it measures, so `unitaryFrag` is
    `false` and `Norm.lean`'s `control?_isSome_of_fresh` cannot see it.  The stage is not under a
    control, so the top level needs only two facts about it: that it elaborates to a ground term
    (this theorem) and that it lowers (`measurePhase_elab_lowers`). -/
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

/-- The record band lowers, by one introduction rule per constructor: `measure`, `cif` and `X`.

    The cell is `Circ.mzInto (base+i) (cb+i)` = `measure (base+i) (cb+i) ⨾ cif (cb+i)
    (X (base+i))`: the measurement writes the record slot, and the wire is reset. The slot
    expression is `cb + i`, the gadget's own 0-based namespace offset by the caller-supplied base;
    neither this proof nor the fuel budget below depends on which expression the caller passes for
    `cb`. -/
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

/-!
## §3. The program — groundness, the lowering, and the two slots -/

/-- A control at a literal wire over a body placed at a literal offset is ground if the body is. -/
theorem isGround_ctrl_embed {q o : Nat} {B : Circ} (h : isGround B = true) :
    isGround (Circ.ctrl (.lit q) (Circ.embed (.lit o) B)) = true := by
  simp [FormalRV.QParam.isGround, FormalRV.QParam.isLitE, h]

/-- **The whole vanilla-Shor program elaborates ground — ∀ `m`, `bits`, `N`, `a`, `ainv`,
    `rec`, ∀ `env`, ∀ `aenv`, ∀ fuel ≥ 31.**

    Layer 1 of `shor_lowers`: `Circ.toBaseCom` returns `none` on any surviving `.call`, `.ite`,
    `forRange*` or `.inv`, so without this there is no `BaseCom` for `shor_S`, `shor_A` or
    `shor_N_moves` to be about.  Nothing here evaluates any parameter — the fourteen loop nodes
    of the closure are handled at abstract trip counts and the three compile-time `ite`s by
    `GA_ite`, so the statement holds at every width. -/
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

/-- **`FormalRV.Examples.Shor.Slots.ShorElabIsGround` holds**, at the fuel `shorFuel = 64 = 33 + 31`
at which `shorLower` is defined. -/
theorem shorElabIsGround_holds : ShorElabIsGround :=
  fun env => shorProg_elab_isGround shorAenv env 33

/-- **`shor_loopsLive` holds**, `shorSpec`'s second argument, from groundness.

The proof does not mention `m`: the field is vacuous on an elaborated program
(`FormalRV/Examples/Shor/GadgetSpec.lean` §8). The obligation with content is
`FormalRV.Examples.Shor.Slots.shor_loopsLiveSource_holds`, on the source, where the `forRange`s are
still present. -/
theorem shor_loopsLive_holds : shor_loopsLive :=
  shor_loopsLive_of_elab_isGround shorElabIsGround_holds

/-! ### §3.1 The lowering

The modexp cell is the only stage that needs an argument about wires. Every other stage is a
`GA` term (`toBaseCom_isSome_of_comReady_ctrlFree` in `FormalRV/QParamSpec/LoweringDomain.lean`
lowers it outright) or `measurePhase` (§2.8).  The cell is `ctrl j (embed m B)`, and `Com.control?`
refuses when `j` lies in the body's support — so the cell lowers at `k < m` and not beyond, which is
why §0.2's bounded rule exists. -/

/-- **Shor's modexp loop lowers**, ∀ `dim`, ∀ `env`, ∀ fuel ≥ 26 per cell.

    Compare `FormalRV.Examples.Shor.Slots.shor_modexp_cell_lowers`, which is the same fact at one
    pinned `(m, bits, N, a, ainv)` with the Boolean guards discharged by `rfl` on a closed
    elaborate. This is the ∀-parametric version: the guards come from `modMulMCP_elab_GA`, and the
    freshness side condition from the loop bound alone. -/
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
  -- the only arithmetic input: the control is wire `j = k` and the body sits at offset `m`
  show (GExpr.var "j").eval (("j", (GExpr.lit 0).eval env shorAenv + k) :: env) shorAenv
      < (GExpr.var "m").eval (("j", (GExpr.lit 0).eval env shorAenv + k) :: env) shorAenv
  rw [eval_var_cons_ne (v := "j") (w := "m") rfl]
  simp only [nexpr_eval, List.find?_cons_of_pos, beq_self_eq_true, Option.map_some,
    Option.getD_some]
  simp only [nexpr_eval] at hk ⊢
  omega

/-- **The whole vanilla-Shor program lowers, and does at least one operation** — ∀ `dim`,
    ∀ `env`, ∀ fuel ≥ 31, at every point with `0 < m`.

    `0 < comOps` comes from the last `H` of the `nparH` band,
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

/-- **`shor_lowers` holds**, `shorSpec`'s first argument: ∀ `dim`, ∀ `env`, at every
    `W`-admitted point: the elaboration of vanilla Shor lowers into the canonical IR, and the
    result does at least one operation.

    From `W` it uses only `0 < m`, for the `0 < comOps` of the `nparH` band. The freshness of the
    modexp control comes from the loop bound `k < m`.

`shor_S_holds` and `shor_A_holds` are both conditional on `shorLower dim env = some C`, so without
this theorem a lowering that refuses everywhere would satisfy them (`Slots.lean` §2.4). -/
theorem shor_lowers_holds : shor_lowers := by
  intro dim env hw
  exact shorProg_elab_lower_ops (dim := dim) env 33 (shor_W_hm hw)

/-! ### §3.2 Negative control for the fuel

The bound `31` of §3 is sufficient and not the least one: at the point below the program is ground
at fuel `29` and not at `28`. The per-gadget budgets are `1 + depth(body)`, which over-counts where
a caller's `seq` nesting already covers a callee's.

Too little fuel gives no error: at fuel `0` elaboration is the identity
(`FormalRV.QParam.elab_fuel_zero`), and `Circ.toBaseCom` then refuses the remaining `call`. -/

/-- A Shor instance with `bits = 3`, at which the deepest path
    (`modMulMCP → modMulInPlace → modMulConst → cAddModN → condSub → condAdd → adder → majChain
    → MAJ`) exists. -/
def fuelProbeEnv : VarEnv :=
  [("m", 3), ("bits", 3), ("N", 15), ("a", 2), ("ainv", 8), ("rec", 40)]

/-- **Negative control**: at fuel `28` the elaborated program is not ground. -/
theorem shorProg_elab_is_not_ground_at_28 :
    isGround (elabAt shorGenv [] 28 fuelProbeEnv FormalRV.QParamSpec.Programs.shor) = false := rfl

/-- At fuel `29` it is ground, at the same point. -/
theorem shorProg_elab_is_ground_at_29 :
    isGround (elabAt shorGenv [] 29 fuelProbeEnv FormalRV.QParamSpec.Programs.shor) = true := rfl

/-!
## §4. The arguments of `shorSpec` -/

/-- `shorSpec`'s first argument, with `shor_lowers` unfolded. -/
theorem hLow_discharged :
    ∀ (dim : Nat) (env : VarEnv), shor_W dim env →
      ∃ C : BaseCom dim, shorLower dim env = some C ∧ 0 < comOps C :=
  shor_lowers_holds

/-- `shorSpec`'s second argument, with `shor_loopsLive` unfolded. -/
theorem hLoops_discharged :
    ∀ (dim : Nat) (env : VarEnv), shor_W dim env →
      loopsRun shorAenv env
        (elabAt shorGenv shorAenv (shorFuel env) env FormalRV.QParamSpec.Programs.shor) = true :=
  shor_loopsLive_holds

/-- **`shorSpec` with slots 1, 2 and 8 supplied and slot 3 reduced to the rail bridge.**

    It is a function and not a `GadgetSpec`. Of the eight arguments of `shorSpec`, the first, second
    and eighth are theorems and the third is replaced by `ShorRailBridge`. -/
noncomputable def shorSpec_structuralSlotsFilled
    (hBridge : ShorRailBridge) (hA : shor_A_holds) (hR : shor_R_holds)
    (hRd : shor_R_depth_holds) (hN : shor_N_moves_holds) : GadgetSpec :=
  shorSpec_nFilled_S_via_rail shor_lowers_holds shor_loopsLive_holds hBridge hA hR hRd hN

/-- The record carries the program `FormalRV.QParamSpec.Programs.shor`. -/
theorem shorSpec_structuralSlotsFilled_carries_the_circuit
    (hBridge : ShorRailBridge) (hA : shor_A_holds) (hR : shor_R_holds)
    (hRd : shor_R_depth_holds) (hN : shor_N_moves_holds) :
    (shorSpec_structuralSlotsFilled hBridge hA hR hRd hN).prog =
    FormalRV.QParamSpec.Programs.shor := rfl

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
