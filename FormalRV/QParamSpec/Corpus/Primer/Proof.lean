/-
  FormalRV.QParamSpec.CorpusPrimer — ★★★★★ **THE DESIGN CORPUS, BOUND TO LEAN.**

  ⚠⚠ **NOTHING HAD EVER READ `FormalRV/QParamSpec/QParam/*.prog`.**  Measured 2026-08-22:
  `grep qparmspec_def … QParam/` returned one docstring and no call site.  The corpus was 8 files,
  110 spec blocks and 141 gadget headers that no proof and no `#guard` had ever opened — the
  `a-green-module-can-be-dead-only-a-consumer-reveals-it` shape, at corpus scale.

  It could not be read, either: the PROGRAM half was refused by `Parser.lean` in all six exercise
  files, because that reader implemented a dialect older than `00_GRAMMAR.md`.  Fourteen fixes on
  2026-08-22 closed the gap — `≤`/`≥` (`:540`), named `program <name>[…]` (`:518`), a bare call as
  the identity placement (`:623-625`), `↦` (`:540`), `≠` (`:540`), wrapped `requires` continuations,
  paren-aware comma splitting, `//` floor division (§1), `use` header merging, accumulating
  `params`, and library files with no `program` section.

  ★ THIS FILE IS THE CONSUMER.  Each binding below is a constant DEFINED BY PARSING the corpus, so
  a theorem about it is a theorem about what the file says.  `01_primer.prog` is the shared-cell
  library `00_GRAMMAR.md` names — `10_DJ` `use`s it, and `MAJ`/`qubitSwap`/`nparH` recur verbatim in
  `50_Shor` — so it is where binding starts.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamMeaning
-- ★★★★★★ THE ONE PROOF PATH.  `c_eval_pure_of_basis_action` and its gate corollaries live there,
-- NOT here — a row that re-derives them is building a second rail.
import FormalRV.QParamSpec.Corpus.Rail
-- §15's RELEASE row.  ⚠ MEASURED BEFORE ADDING, because this tree counts builds in 40-minute
-- units: `ZeroAt` is ALREADY in scope through `Grover.lean` (which `Rail` pulls transitively), so
-- this import costs `MeasAdderClassical`, not the 4,700-line module.  ★ The release calculus is
-- BUILT and must not be re-derived; `zeroAt_mzInto_cell` is its surface-syntax arm, and `mz` is
-- the corpus's first consumer of it.
import FormalRV.QParamSpec.MeasAdderAncilla
-- for `controlled_Rz_acts_on_basis_correct` — `rungCell` (§14) is a CONTROLLED phase, and the
-- lowering emits `BaseUCom.controlled_Rz` definitionally (`GateLangLower.lean:133`).
import FormalRV.QPE.ControlledGates

namespace FormalRV.QParamSpec.CorpusPrimer

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail

/-! ## §1 THE PROGRAM HALF — the corpus's gadgets, as `GadgetDef`s

⚠ `prog_env`, not `prog_def`: `01_primer.prog` is a LIBRARY — it declares twelve gadgets and no
`program` section, which `00_GRAMMAR.md` explicitly sanctions ("Shared cells belong in
`01_primer.prog`, which every other file `use`s"). `prog_def` would have nothing to name. -/

prog_env primerGadgets from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog"

/-! ## §2 THE SPEC HALF — the corpus's blocks, as `SpecBlock`s

Read by `qparmspec_def` through `QParamParser`, which resolves the `define` table (`bit`, `delta`,
`popCountBelow`, `maj3`, `hIter`, `djF`) that the program reader deliberately does not read. -/

qparmspec_def probeReq  from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "probe"
qparmspec_defs primerDefs from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog"

/-! ## §3 ★★★ THE FIRST PINS — the corpus is really what these constants say

`rfl`, so a drifting `.prog` moves these and not merely a comment. -/

/-- ★★★ **`probe`'s BODY IS `CX(0,1)` — from the FILE, not from a Lean `def`.**

`00_GRAMMAR.md`'s primer writes `gadget probe[q: 2](): CX(0, 1)`, and `primerGadgets` is the
`prog_env` PARSE of that file, so this `rfl` says the corpus term and the Lean term are one object.
Edit the `.prog` and this line moves. -/
theorem probe_body :
    (primerGadgets.find? (fun d => d.name == "probe")).map GadgetDef.body
      = some (Circ.CX (.lit 0) (.lit 1)) := rfl

/-! ### §3b THE SPEC SIDE, PINNED THE SAME WAY

Each of these is `rfl` against the `qparmspec_def` constant, so it states what the FILE says.  They
are the shape the proof of `probe` has to hit, fixed before the proof is attempted — a proof written
against a remembered shape is a proof of the wrong thing. -/

/-- `probe` opens with `∀ u < 2 . ∀ v < 2 .`, and BOTH binders are carried.

⚠ This is the fact that was silently false until 2026-08-22: `specTriple` ignored `binders`, so the
block MEANT only its `u = v = 0` instance.  60 of the corpus's 75 blocks open with a binder. -/
theorem probe_binders :
    probeReq.binders = [("u", some (.lit 2)), ("v", some (.lit 2))] := rfl

/-- The precondition is `1 < dim` — the only thing the cell needs. -/
theorem probe_requires :
    probeReq.requires = SProp'.cmp .lt (.lit 1) (.var "dim") := rfl

/-- ★★★ **`assumes` IS `|u⟩_q[0] ⊗ |v⟩_q[1]`** — a TENSOR of two single-wire `ketE` writers. -/
theorem probe_assumes :
    probeReq.assumes
      = some { ket := .w (.tensor (.ketE (.var "u") (.one .q (.lit 0)))
                                  (.ketE (.var "v") (.one .q (.lit 1)))) } := rfl

/-- ★★★ **`ensures` IS `|u⟩_q[0] ⊗ |u ⊕ v⟩_q[1]`** — the CNOT's basis action, as the file writes it.

★ It is a bare WRITER, so `specTriple` takes the `satisfiesWriter` branch: the obligation is that
the output state is STABILISED by this band's projector, and `satisfiesWriter_of_support` reduces
that to one-sided support plus Hermiticity. -/
theorem probe_ensures :
    probeReq.ensures
      = some { ket := .w (.tensor (.ketE (.var "u") (.one .q (.lit 0)))
                                  (.ketE (.xor (.var "u") (.var "v")) (.one .q (.lit 1)))) } := rfl

/-- …and therefore the `ensures` really is a writer, so the branch above is the one that fires. -/
theorem probe_ensures_is_a_writer :
    (probeReq.ensures.bind FormalRV.QParamSpec.QParamSpec.Meaning.Assertion.asWriter).isSome = true :=
  rfl

/-! ## §4 ★★★★★★ THE JOIN TO THE OLD DESIGN — corpus `Circ` ⟶ `elabAt` ⟶ `BaseCom`

⚠⚠ **`specTriple` TAKES A `BaseCom dim`, AND THE CORPUS GIVES A `Circ`.**  Every corpus proof has to
cross that join, and it is the SAME join the shipped lanes cross (`DJ.djOracle_lower_eq` is the
model): elaborate the parametric term against its `GadgetEnv`, then lower the ground result.

★ Pinned here rather than assumed, because both halves can fail silently: `elabAt` returns a `Circ`
whatever happens (a stuck `.call` is still a `Circ`), and `toBaseCom` returns an `Option` whose
`none` a lane could carry unnoticed — `tobaseCom-refuses-call-transport-vacuous` is that shape.

★ MEASURED (`#eval`, before writing this): `elabAt primerGadgets [] 8 [] (call "probe" [] id)`
reduces to `Circ.CX (.lit 0) (.lit 1)` and `isGround` is `true`. -/

/-- ★★★ **THE CORPUS'S `probe`, ELABORATED, IS `CX(0,1)` — GROUND.**  `rfl`: the gadget environment
    is the `prog_env` parse, so this says the FILE's cell inlines to that term. -/
theorem probe_elab (env : VarEnv) :
    FormalRV.QParam.elabAt primerGadgets [] 8 env (Circ.call "probe" [] MapExpr.idM)
      = Circ.CX (.lit 0) (.lit 1) := rfl

/-- ★★★★★ **…AND IT LOWERS.**  The `Option` is `some`, so the obligation is about a REAL circuit —
    the anti-vacuity `LoweringCert` D1 exists to force. -/
theorem probe_lower (dim : Nat) (env : VarEnv) (off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] 8 env
        (Circ.call "probe" [] MapExpr.idM)).toBaseCom [] dim env off
      = some (Com.embedU (BaseUCom.CNOT (off + 0) (off + 1))) := rfl

/-! ## §5 ★★★★★★ THE FIRST CORPUS OBLIGATION, **PROVED**

⚠⚠ Everything above this line is a PIN — `rfl` facts about what the file SAYS.  A corpus of pins is
still the `a-green-module-can-be-dead-only-a-consumer-reveals-it` shape one level up: it proves the
parse, not the program.  This section is the first place a corpus block is DISCHARGED.

★ The obligation is `probeReq`'s, verbatim: both binders (`∀ u < 2 . ∀ v < 2 .`), the parsed
`assumes`, and the parsed `ensures`.  Nothing is restated — `probe_binders`/`probe_assumes`/
`probe_ensures` are rewritten INTO the goal, so if the `.prog` moves, this proof breaks. -/

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
/-- ★★★★★ **`probe` SATISFIES THE SPEC THE FILE WRITES FOR IT.**

The `ensures` is a bare writer, so the branch is `satisfiesWriter`: the output must be STABILISED by
the band projector of `|u⟩_q[0] ⊗ |u ⊕ v⟩_q[1]`.  `satisfiesWriter_of_support` reduces the two-sided
statement to one-sided support (the state is a pure outer product, hence Hermitian), and then the
two cells are discharged independently by `f_to_vec_proj_eq`.

★ `u ⊕ v` is the file's spelling and `gate_cx_acts_on_basis` produces `xor (f target) (f control)` —
the OPPOSITE order.  `Nat.testBit_xor` plus `Bool.xor_comm` is the whole reconciliation; `rw` cannot
do it because the goal holds `Nat.xor` where the lemma holds `^^^`, so it goes through `exact`. -/
theorem probe_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (h1 : 1 < dim) :
    specTriple probeReq de fuel c dim (Com.embedU (BaseUCom.CNOT 0 1)) := by
  have h0 : 0 < dim := by omega
  unfold specTriple
  rw [probe_binders]
  intro ju hju jv hjv
  show (match probeReq.assumes, probeReq.ensures with
        | some pre, some post => _
        | _, _ => False)
  rw [probe_assumes, probe_ensures]
  simp only [Assertion.asWriter, underBinders, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ (by rfl)]
  -- name the input assignment
  set cc := (c.withVar "u" (ju : ℂ)).withVar "v" (jv : ℂ) with hcc
  set g := basisOf de fuel cc
      ((Writer.ketE (SExpr.var "u") (Band.one Space.q (SExpr.lit 0))).tensor
        (Writer.ketE (SExpr.var "v") (Band.one Space.q (SExpr.lit 1)))) (fun _ => false) with hg
  -- the channel, on a pure basis state
  rw [c_eval_embedU_pure]
  have hact : uc_eval (BaseUCom.CNOT 0 1 : BaseUCom dim) * f_to_vec dim g
      = f_to_vec dim (update g 1 (xor (g 1) (g 0))) := by
    rw [← Gate.toUCom_CX dim 0 1]
    exact gate_cx_acts_on_basis dim 0 1 h0 h1 (by omega) g
  rw [hact]
  -- the two wire values of the EVOLVED assignment
  have hg0 : (update g 1 (xor (g 1) (g 0))) 0 = g 0 := by simp [update]
  have hg1 : (update g 1 (xor (g 1) (g 0))) 1 = xor (g 1) (g 0) := by simp [update]
  -- one-sided support, then `satisfiesWriter_of_support` lifts it to the two-sided form
  refine satisfiesWriter_of_support _ _ _ _ _ _ (outer_conjTranspose _) ?_
  show Writer.proj de fuel cc dim _ * _ = _
  rw [writer_tensor_is_mul, writer_ketE_is_padBand, writer_ketE_is_padBand]
  have hw0 : Band.wires de fuel cc (Band.one Space.q (SExpr.lit 0)) = [0] := by
    simp [Band.wires, toN, toI, SExpr.evalF]
  have hw1 : Band.wires de fuel cc (Band.one Space.q (SExpr.lit 1)) = [1] := by
    simp [Band.wires, toN, toI, SExpr.evalF]
  rw [hw0, hw1]
  simp only [padBand, List.zipIdx, List.foldl, one_mul]
  -- the evolved assignment's two wire values
  have hgv : g 0 = Nat.testBit (toN (SExpr.evalF de fuel cc (SExpr.var "u"))) 0
           ∧ g 1 = Nat.testBit (toN (SExpr.evalF de fuel cc (SExpr.var "v"))) 0 := by
    constructor <;> simp [hg, basisOf, writeBits, Band.wires, toN, toI, SExpr.evalF, List.zipIdx, setAt]
  obtain ⟨hgu, hgvv⟩ := hgv
  set G := update g 1 (xor (g 1) (g 0)) with hG
  have e0 : G 0 = Nat.testBit (toN (SExpr.evalF de fuel cc (SExpr.var "u"))) 0 := by
    rw [hg0, hgu]
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  have e1 : G 1 = Nat.testBit (toN (SExpr.evalF de fuel cc ((SExpr.var "u").xor (SExpr.var "v")))) 0 := by
    rw [hg1, hgu, hgvv]
    simp only [SExpr.evalF]
    rw [rt]
    exact (Bool.xor_comm _ _).trans (Nat.testBit_xor _ _ _).symm
  -- each cell's projector fixes the state; then the two compose
  have p0 : BaseUCom.proj 0 dim (G 0) * f_to_vec dim G = f_to_vec dim G :=
    f_to_vec_proj_eq dim 0 h0 _ G rfl
  have p1 : BaseUCom.proj 1 dim (G 1) * f_to_vec dim G = f_to_vec dim G :=
    f_to_vec_proj_eq dim 1 h1 _ G rfl
  rw [← e0, ← e1]
  calc (BaseUCom.proj 0 dim (G 0) * BaseUCom.proj 1 dim (G 1)) * (f_to_vec dim G * (f_to_vec dim G)ᴴ)
      = BaseUCom.proj 0 dim (G 0) * (BaseUCom.proj 1 dim (G 1) * f_to_vec dim G) * (f_to_vec dim G)ᴴ := by
        simp [Matrix.mul_assoc]
    _ = f_to_vec dim G * (f_to_vec dim G)ᴴ := by rw [p1, p0]

open FormalRV.QParamSpec.QParamSpec.Meaning in
/-- ★★★★★★ **THE TWO HALVES MEET.**  The circuit is not named here — it is whatever the CORPUS
lowers to, and the spec is whatever the CORPUS parses.  This is the shape every remaining row has to
land in, and it is the join the user named: parametric `Circ` ⟶ `elabAt` ⟶ `BaseCom` ⟶ semantics.

⚠ Stated with the lowering as a HYPOTHESIS rather than `probe_lower` inlined, so the `Option` cannot
be discharged by a `none` slipping through — `tobaseCom-refuses-call-transport-vacuous` is that
failure, and `probe_lower` is what supplies the `some`. -/
theorem probe_meets_its_spec (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (h1 : 1 < dim)
    (env : VarEnv) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt primerGadgets [] 8 env
            (Circ.call "probe" [] MapExpr.idM)).toBaseCom [] dim env 0 = some C) :
    specTriple probeReq de fuel c dim C := by
  rw [probe_lower] at hC
  cases hC
  exact probe_correct de fuel c dim h1

/-! ## §6 ★★★★★ THE SECOND ROW — the first CHAIN

★ `probe` was one gate.  `deferMz` is a CHAIN, and chains are where a per-gadget proof would start
duplicating.  The rule it needs — `c_eval_cx_basis` — does NOT live here: it lives in
`FormalRV.QParamSpec.CorpusRail` as a two-line corollary of `c_eval_pure_of_basis_action`, so that
`MAJ`'s Toffoli and every adder cell downstream reuse the same theorem rather than a sibling of it.

⚠ `deferMz` is also the first row whose wires are PARAMETRIC — `q[a]`, `q[w]`, not `q[0]`, `q[1]`.
The hypotheses below are exactly the block's own `requires` (`a ≠ w ∧ a < dim ∧ w < dim`); nothing
stronger is assumed, and `hA`/`hW` merely NAME what the context reads those two variables as. -/

qparmspec_def deferMzReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "deferMz"

/-- ★★★ **`deferMz` LOWERS TO TWO CNOTs** — `Com.useq`, from the corpus's `CX(a,w); CX(w,a)`. -/
theorem deferMz_lower (dim A W off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("a",A),("w",W)]
        (Circ.call "deferMz" [GExpr.var "a", GExpr.var "w"] MapExpr.idM)).toBaseCom
          [] dim [("a",A),("w",W)] off
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (off+A) (off+W)))
                       (Com.embedU (BaseUCom.CNOT (off+W) (off+A)))) := rfl

/-! ### §6b the parsed spec, pinned -/

theorem deferMz_binders : deferMzReq.binders = [("v", some (.lit 2))] := rfl
theorem deferMz_assumes : deferMzReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "v") (.one .q (.var "a")))
                                (.ketConst false (.one .q (.var "w")))) } := rfl
theorem deferMz_ensures : deferMzReq.ensures
    = some { ket := .w (.tensor (.ketConst false (.one .q (.var "a")))
                                (.ketE (.var "v") (.one .q (.var "w")))) } := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ★★★★★ **`deferMz` MOVES THE BIT AND CLEARS THE SOURCE** — `|v⟩_q[a] ⊗ |0⟩_q[w]` becomes
`|0⟩_q[a] ⊗ |v⟩_q[w]`, which is the corpus's own `ensures`, rewritten into the goal.

★ The two CNOTs are applied in order through `c_eval_cx_basis`; the middle assignment `f1` has BOTH
wires holding `v`, and the second CNOT is what clears `a`.  That `xor v v = false` step is the whole
content of the gadget, and it is where a wrong gate order would be caught. -/
theorem deferMz_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim A W : Nat)
    (hA : ∀ z : ℂ, toN (SExpr.evalF de fuel (c.withVar "v" z) (SExpr.var "a")) = A)
    (hW : ∀ z : ℂ, toN (SExpr.evalF de fuel (c.withVar "v" z) (SExpr.var "w")) = W)
    (hAd : A < dim) (hWd : W < dim) (hne : A ≠ W) :
    specTriple deferMzReq de fuel c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT A W)) (Com.embedU (BaseUCom.CNOT W A))) := by
  refine specTriple_of_basis_relabel deferMzReq de fuel c dim _ _ _
    (fun c' => setAt (setAt (fun _ => false) A false)
                 W (Nat.testBit (toN (SExpr.evalF de fuel c' (SExpr.var "v"))) 0))
    deferMz_assumes deferMz_ensures rfl rfl ?_
  rw [deferMz_binders]
  intro jv hjv
  set cc := c.withVar "v" (jv : ℂ) with hcc
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  have hv : toN (SExpr.evalF de fuel cc (SExpr.var "v")) = jv := by
    simp only [SExpr.evalF, hcc]; simp [Ctx.withVar, Ctx.lookupVar, rt]
  have hwa : Band.wires de fuel cc (Band.one Space.q (SExpr.var "a")) = [A] := by
    simp [Band.wires, hcc, hA]
  have hww : Band.wires de fuel cc (Band.one Space.q (SExpr.var "w")) = [W] := by
    simp [Band.wires, hcc, hW]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hww, hv, List.zipIdx, List.map, List.cons_append,
               List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hAd, by simp [setAt, hne, hv]⟩
    · exact ⟨hWd, by simp [setAt, hv]⟩
  · have hin : basisOf de fuel cc (.tensor (.ketE (.var "v") (.one .q (.var "a")))
                    (.ketConst false (.one .q (.var "w")))) (fun _ => false)
        = setAt (setAt (fun _ => false) A (Nat.testBit jv 0)) W false := by
      simp [basisOf, writeBits, hwa, hww, hv, List.zipIdx]
    rw [hin]
    simp only [hv]
    show c_eval (Com.embedU (BaseUCom.CNOT W A))
           (c_eval (Com.embedU (BaseUCom.CNOT A W))
             (f_to_vec dim _ * (f_to_vec dim _)ᴴ)) = _
    set g := setAt (setAt (fun _ => false) A (Nat.testBit jv 0)) W false with hgd
    rw [c_eval_cx_basis dim A W hAd hWd hne g]
    set f1 := update g W (xor (g W) (g A)) with hf1
    rw [c_eval_cx_basis dim W A hWd hAd (Ne.symm hne) f1]
    have hfin : update f1 A (xor (f1 A) (f1 W))
        = setAt (setAt (fun _ => false) A false) W (Nat.testBit jv 0) := by
      funext k
      simp only [hf1, hgd, update, setAt]
      by_cases h0 : k = A <;> by_cases h1 : k = W <;>
        simp [h0, h1, hne, Ne.symm hne]
    rw [hfin]
    rfl

/-! ## §7 ★★★★ THE THIRD ROW — the core lemma pays for itself

`qubitSwap` is `CX(a,b); CX(b,a); CX(a,b)`.  It needed NO new semantics: three applications of
`c_eval_cx_basis` and one Bool identity.  That is the point of having factored it.

⚠ The corpus nests `;` to the RIGHT — `seq A (seq B C)`, not `seq (seq A B) C`.  The left-nested
pin was refused by `rfl`, which is the parser telling the truth about its own output. -/

qparmspec_def qubitSwapReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "qubitSwap"

theorem qubitSwap_binders :
    qubitSwapReq.binders = [("u", some (.lit 2)), ("v", some (.lit 2))] := rfl
theorem qubitSwap_assumes : qubitSwapReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                                (.ketE (.var "v") (.one .q (.var "b")))) } := rfl
theorem qubitSwap_ensures : qubitSwapReq.ensures
    = some { ket := .w (.tensor (.ketE (.var "v") (.one .q (.var "a")))
                                (.ketE (.var "u") (.one .q (.var "b")))) } := rfl

theorem qubitSwap_lower (dim A B off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("a",A),("b",B)]
        (Circ.call "qubitSwap" [GExpr.var "a", GExpr.var "b"] MapExpr.idM)).toBaseCom
          [] dim [("a",A),("b",B)] off
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (off+A) (off+B)))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+B) (off+A)))
                          (Com.embedU (BaseUCom.CNOT (off+A) (off+B))))) := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ★★★★★ **`qubitSwap` REALLY SWAPS** — `|u⟩_q[a] ⊗ |v⟩_q[b]` becomes `|v⟩_q[a] ⊗ |u⟩_q[b]`.

★ Three CNOTs, three applications of `c_eval_cx_basis` — the core lemma written for `deferMz` pays
for itself here with no new matrix algebra at all.  What is left after the three rewrites is one
BOOLEAN identity, `a ⊕ (b ⊕ a) = b`: the middle wire's contribution cancels.  `simp` does not
normalise it, so it is closed by a two-way case split, which is total on `Bool`. -/
theorem qubitSwap_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim A B : Nat)
    (hA : ∀ z1 z2 : ℂ, toN (SExpr.evalF de fuel
            ((c.withVar "u" z1).withVar "v" z2) (SExpr.var "a")) = A)
    (hB : ∀ z1 z2 : ℂ, toN (SExpr.evalF de fuel
            ((c.withVar "u" z1).withVar "v" z2) (SExpr.var "b")) = B)
    (hAd : A < dim) (hBd : B < dim) (hne : A ≠ B) :
    specTriple qubitSwapReq de fuel c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT A B))
        (Com.useq (Com.embedU (BaseUCom.CNOT B A))
                  (Com.embedU (BaseUCom.CNOT A B)))) := by
  unfold specTriple
  rw [qubitSwap_binders]
  intro ju hju jv hjv
  show (match qubitSwapReq.assumes, qubitSwapReq.ensures with
        | some pre, some post => _
        | _, _ => False)
  rw [qubitSwap_assumes, qubitSwap_ensures]
  simp only [Assertion.asWriter, underBinders, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ (by rfl)]
  set cc := (c.withVar "u" (ju : ℂ)).withVar "v" (jv : ℂ) with hcc
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  have hu : toN (SExpr.evalF de fuel cc (SExpr.var "u")) = ju := by
    simp only [SExpr.evalF, hcc]; simp [Ctx.withVar, Ctx.lookupVar, rt]
  have hv : toN (SExpr.evalF de fuel cc (SExpr.var "v")) = jv := by
    simp only [SExpr.evalF, hcc]; simp [Ctx.withVar, Ctx.lookupVar, rt]
  have hwa : Band.wires de fuel cc (Band.one Space.q (SExpr.var "a")) = [A] := by
    simp [Band.wires, hcc, hA]
  have hwb : Band.wires de fuel cc (Band.one Space.q (SExpr.var "b")) = [B] := by
    simp [Band.wires, hcc, hB]
  have hgdef : basisOf de fuel cc
      ((Writer.ketE (SExpr.var "u") (Band.one Space.q (SExpr.var "a"))).tensor
        (Writer.ketE (SExpr.var "v") (Band.one Space.q (SExpr.var "b")))) (fun _ => false)
      = setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0) := by
    simp [basisOf, writeBits, hwa, hwb, hu, hv, List.zipIdx]
  rw [hgdef]
  set g := setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0) with hg
  have hgA : g A = Nat.testBit ju 0 := by simp [hg, setAt, hne]
  have hgB : g B = Nat.testBit jv 0 := by simp [hg, setAt]
  show satisfiesWriter de fuel cc dim _
      (c_eval (Com.embedU (BaseUCom.CNOT A B))
        (c_eval (Com.embedU (BaseUCom.CNOT B A))
          (c_eval (Com.embedU (BaseUCom.CNOT A B)) _)))
  rw [c_eval_cx_basis dim A B hAd hBd hne g]
  set f1 := update g B (xor (g B) (g A)) with hf1
  rw [c_eval_cx_basis dim B A hBd hAd (Ne.symm hne) f1]
  set f2 := update f1 A (xor (f1 A) (f1 B)) with hf2
  rw [c_eval_cx_basis dim A B hAd hBd hne f2]
  set f3 := update f2 B (xor (f2 B) (f2 A)) with hf3
  have hf3A : f3 A = Nat.testBit jv 0 := by
    simp only [hf3, hf2, hf1, update]
    simp [hne, Ne.symm hne, hgA, hgB]
    -- `a ⊕ (b ⊕ a) = b`: the swap's middle wire cancels.  Bool, so case-split and `rfl`.
    generalize decide (ju % 2 = 1) = x
    generalize decide (jv % 2 = 1) = y
    cases x <;> cases y <;> rfl
  have hf3B : f3 B = Nat.testBit ju 0 := by
    simp only [hf3, hf2, hf1, update]
    simp [hne, Ne.symm hne, hgA, hgB]
  refine satisfiesWriter_of_support _ _ _ _ _ _ (outer_conjTranspose _) ?_
  show Writer.proj de fuel cc dim _ * _ = _
  rw [writer_tensor_is_mul, writer_ketE_is_padBand, writer_ketE_is_padBand, hwa, hwb]
  simp only [padBand, List.zipIdx, List.foldl, one_mul]
  rw [show Nat.testBit (toN (SExpr.evalF de fuel cc (SExpr.var "v"))) 0 = f3 A from by rw [hv, hf3A],
      show Nat.testBit (toN (SExpr.evalF de fuel cc (SExpr.var "u"))) 0 = f3 B from by rw [hu, hf3B]]
  have p0 : BaseUCom.proj A dim (f3 A) * f_to_vec dim f3 = f_to_vec dim f3 :=
    f_to_vec_proj_eq dim A hAd _ f3 rfl
  have p1 : BaseUCom.proj B dim (f3 B) * f_to_vec dim f3 = f_to_vec dim f3 :=
    f_to_vec_proj_eq dim B hBd _ f3 rfl
  calc (BaseUCom.proj A dim (f3 A) * BaseUCom.proj B dim (f3 B)) * (f_to_vec dim f3 * (f_to_vec dim f3)ᴴ)
      = BaseUCom.proj A dim (f3 A) * (BaseUCom.proj B dim (f3 B) * f_to_vec dim f3) * (f_to_vec dim f3)ᴴ := by
        simp [Matrix.mul_assoc]
    _ = f_to_vec dim f3 * (f_to_vec dim f3)ᴴ := by rw [p1, p0]

/-! ## §8 ★★★★★★ `MAJ` — the LAST basis row in the primer, and the FIRST that reads a `define`

This row is the one that pays for `CorpusRail`.  It needs a TOFFOLI, which cost two lines
(`c_eval_ccx_basis`) instead of a second copy of the CNOT proof, and it needs `maj3` — the first
corpus `define` any proof has ever evaluated.

⚠⚠ **`maj3` IS `SExpr.app`, AND AN UNRESOLVED `app` EVALUATES TO `0` SILENTLY.**  So this theorem is
stated with `primerDefs` — the `qparmspec_defs` PARSE of the same file — and NOT with an arbitrary
`DefEnv`.  Against `de = []` the `ensures` would read `|0⟩_q[cin]`, the row would be a different
claim, and it would still be green.  `maj3_lookup` is the `rfl` that rules that out.

★ The gadget is `CX(cin,b); CX(cin,a); CCX(a,b,cin)`, and the middle state is the content: after the
two CNOTs both `a` and `b` hold their operand XOR the carry-in, and the Toffoli then ANDs exactly
those two differences into `cin` — which is `w ⊕ ((u⊕w)·(v⊕w))`, the file's own `maj3`.

⚠ The `define` is read through the recipe in `CorpusRail` §3, not by `simp`: `SExpr.evalF` is
well-founded (so the unfold needs its equation lemma), the `find?` is `rfl` but `simp` cannot reduce
a `String` `==`, and a bare `rw [SExpr.evalF]` hits the RIGHT-hand side first. -/

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo

qparmspec_def majReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "MAJ"

theorem maj_binders : majReq.binders
    = [("u", some (.lit 2)), ("v", some (.lit 2)), ("w", some (.lit 2))] := rfl

theorem maj_assumes : majReq.assumes
    = some { ket := .w (.tensor (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                                         (.ketE (.var "v") (.one .q (.var "b"))))
                                (.ketE (.var "w") (.one .q (.var "cin")))) } := rfl

theorem maj_ensures : majReq.ensures
    = some { ket := .w (.tensor (.tensor (.ketE (.xor (.var "u") (.var "w")) (.one .q (.var "a")))
                                         (.ketE (.xor (.var "v") (.var "w")) (.one .q (.var "b"))))
                                (.ketE (.app "maj3" [.var "u", .var "v", .var "w"])
                                       (.one .q (.var "cin")))) } := rfl

theorem maj_lower (dim A B CIN off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("a",A),("b",B),("cin",CIN)]
        (Circ.call "MAJ" [GExpr.var "a", GExpr.var "b", GExpr.var "cin"] MapExpr.idM)).toBaseCom
          [] dim [("a",A),("b",B),("cin",CIN)] off
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (off+CIN) (off+B)))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+CIN) (off+A)))
                          (Com.embedU (BaseUCom.CCX (off+A) (off+B) (off+CIN))))) := rfl


theorem maj3_lookup : primerDefs.find? (fun p => p.1 == "maj3")
    = some ("maj3", { params := ["u","v","w"],
                      body := (SExpr.var "w").xor
                                (SExpr.mul ((SExpr.var "u").xor (SExpr.var "w"))
                                           ((SExpr.var "v").xor (SExpr.var "w"))) }) := rfl

set_option maxHeartbeats 1000000 in
theorem maj3_unfold (fuel : Nat) (c : Ctx) (a b d : SExpr) :
    SExpr.evalF primerDefs (fuel+1) c (SExpr.app "maj3" [a, b, d])
      = SExpr.evalF primerDefs fuel
          { c with vars := [("u", SExpr.evalF primerDefs fuel c a),
                            ("v", SExpr.evalF primerDefs fuel c b),
                            ("w", SExpr.evalF primerDefs fuel c d)] ++ c.vars }
          ((SExpr.var "w").xor
            (SExpr.mul ((SExpr.var "u").xor (SExpr.var "w"))
                       ((SExpr.var "v").xor (SExpr.var "w")))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [maj3_lookup]
  rfl

/-- the three parameter lookups in the callee's context — `rfl`, because `simp` cannot
    reduce a `String` `==` (Bool-valued, not a Decidable prop). -/
theorem majctx_u (c : Ctx) (x y z : ℂ) :
    ({ c with vars := [("u",x),("v",y),("w",z)] ++ c.vars } : Ctx).lookupVar "u" = x := rfl
theorem majctx_v (c : Ctx) (x y z : ℂ) :
    ({ c with vars := [("u",x),("v",y),("w",z)] ++ c.vars } : Ctx).lookupVar "v" = y := rfl
theorem majctx_w (c : Ctx) (x y z : ℂ) :
    ({ c with vars := [("u",x),("v",y),("w",z)] ++ c.vars } : Ctx).lookupVar "w" = z := rfl

-- what does the maj3 VALUE reduce to?
set_option maxHeartbeats 1000000 in
theorem maj3_value (F : Nat) (c : Ctx) (ju jv jw : Nat)
    (hu : c.lookupVar "u" = (ju:ℂ)) (hv : c.lookupVar "v" = (jv:ℂ)) (hw : c.lookupVar "w" = (jw:ℂ)) :
    toN (SExpr.evalF primerDefs (F+1) c (SExpr.app "maj3" [.var "u", .var "v", .var "w"]))
      = Nat.xor jw ((Nat.xor ju jw) * (Nat.xor jv jw)) := by
  rw [maj3_unfold]
  simp only [SExpr.evalF, majctx_u, majctx_v, majctx_w, hu, hv, hw]
  norm_num [toN, toI]
  congr 1
  rw [← Nat.cast_mul, Int.floor_natCast, Int.toNat_natCast]


set_option maxHeartbeats 2000000 in
theorem maj_correct (F : Nat) (c : Ctx) (dim A B CIN : Nat)
    (hA : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF primerDefs (F+1)
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "a")) = A)
    (hB : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF primerDefs (F+1)
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "b")) = B)
    (hC : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF primerDefs (F+1)
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "cin")) = CIN)
    (hAd : A < dim) (hBd : B < dim) (hCd : CIN < dim)
    (hAB : A ≠ B) (hAC : A ≠ CIN) (hBC : B ≠ CIN) :
    specTriple majReq primerDefs (F+1) c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT CIN B))
        (Com.useq (Com.embedU (BaseUCom.CNOT CIN A))
                  (Com.embedU (BaseUCom.CCX A B CIN)))) := by
  unfold specTriple
  rw [maj_binders]
  intro ju hju jv hjv jw hjw
  show (match majReq.assumes, majReq.ensures with
        | some pre, some post => _
        | _, _ => False)
  rw [maj_assumes, maj_ensures]
  simp only [Assertion.asWriter, underBinders, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ (by rfl)]
  set cc := ((c.withVar "u" (ju:ℂ)).withVar "v" (jv:ℂ)).withVar "w" (jw:ℂ) with hcc
  -- the three binder bounds, as plain numerals
  have h2 : ∀ (cx : Ctx), toN (SExpr.evalF primerDefs (F+1) cx (SExpr.lit 2)) = 2 := by
    intro cx; simp [SExpr.evalF, toN, toI]
  rw [h2] at hju hjv hjw
  -- the three binder values, read back out of the context
  have hlu : cc.lookupVar "u" = (ju:ℂ) := by rw [hcc]; rfl
  have hlv : cc.lookupVar "v" = (jv:ℂ) := by rw [hcc]; rfl
  have hlw : cc.lookupVar "w" = (jw:ℂ) := by rw [hcc]; rfl
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  have hu : toN (SExpr.evalF primerDefs (F+1) cc (SExpr.var "u")) = ju := by
    simp only [SExpr.evalF, hlu]; exact rt ju
  have hv : toN (SExpr.evalF primerDefs (F+1) cc (SExpr.var "v")) = jv := by
    simp only [SExpr.evalF, hlv]; exact rt jv
  have hw : toN (SExpr.evalF primerDefs (F+1) cc (SExpr.var "w")) = jw := by
    simp only [SExpr.evalF, hlw]; exact rt jw
  -- the three bands
  have hwa : Band.wires primerDefs (F+1) cc (Band.one Space.q (SExpr.var "a")) = [A] := by
    simp [Band.wires, hcc, hA]
  have hwb : Band.wires primerDefs (F+1) cc (Band.one Space.q (SExpr.var "b")) = [B] := by
    simp [Band.wires, hcc, hB]
  have hwc : Band.wires primerDefs (F+1) cc (Band.one Space.q (SExpr.var "cin")) = [CIN] := by
    simp [Band.wires, hcc, hC]
  have hgdef : basisOf primerDefs (F+1) cc
      ((Writer.tensor (Writer.ketE (SExpr.var "u") (Band.one Space.q (SExpr.var "a")))
                      (Writer.ketE (SExpr.var "v") (Band.one Space.q (SExpr.var "b")))).tensor
        (Writer.ketE (SExpr.var "w") (Band.one Space.q (SExpr.var "cin")))) (fun _ => false)
      = setAt (setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0))
              CIN (Nat.testBit jw 0) := by
    simp [basisOf, writeBits, hwa, hwb, hwc, hu, hv, hw, List.zipIdx]
  rw [hgdef]
  set g := setAt (setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0))
             CIN (Nat.testBit jw 0) with hg
  have hgA : g A = Nat.testBit ju 0 := by simp [hg, setAt, hAB, hAC]
  have hgB : g B = Nat.testBit jv 0 := by simp [hg, setAt, hBC]
  have hgC : g CIN = Nat.testBit jw 0 := by simp [hg, setAt]
  show satisfiesWriter primerDefs (F+1) cc dim _
      (c_eval (Com.embedU (BaseUCom.CCX A B CIN))
        (c_eval (Com.embedU (BaseUCom.CNOT CIN A))
          (c_eval (Com.embedU (BaseUCom.CNOT CIN B)) _)))
  rw [c_eval_cx_basis dim CIN B hCd hBd (Ne.symm hBC) g]
  set f1 := update g B (xor (g B) (g CIN)) with hf1
  rw [c_eval_cx_basis dim CIN A hCd hAd (Ne.symm hAC) f1]
  set f2 := update f1 A (xor (f1 A) (f1 CIN)) with hf2
  rw [c_eval_ccx_basis dim A B CIN hAd hBd hCd hAB hAC hBC f2]
  set f3 := update f2 CIN (xor (f2 CIN) (f2 A && f2 B)) with hf3
  have hf3A : f3 A = xor (Nat.testBit ju 0) (Nat.testBit jw 0) := by
    simp only [hf3, hf2, hf1, update]
    simp [hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC, Ne.symm hBC, hgA, hgB, hgC]
  have hf3B : f3 B = xor (Nat.testBit jv 0) (Nat.testBit jw 0) := by
    simp only [hf3, hf2, hf1, update]
    simp [hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC, Ne.symm hBC, hgA, hgB, hgC]
  have hf3C : f3 CIN = xor (Nat.testBit jw 0)
      ((xor (Nat.testBit ju 0) (Nat.testBit jw 0)) && (xor (Nat.testBit jv 0) (Nat.testBit jw 0))) := by
    simp only [hf3, hf2, hf1, update]
    simp [hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC, Ne.symm hBC, hgA, hgB, hgC]
  refine satisfiesWriter_of_support _ _ _ _ _ _ (outer_conjTranspose _) ?_
  show Writer.proj primerDefs (F+1) cc dim _ * _ = _
  rw [writer_tensor_is_mul, writer_tensor_is_mul,
      writer_ketE_is_padBand, writer_ketE_is_padBand, writer_ketE_is_padBand, hwa, hwb, hwc]
  simp only [padBand, List.zipIdx, List.foldl, one_mul]
  -- the three ensures bits ARE the three evolved wires
  have ea : Nat.testBit (toN (SExpr.evalF primerDefs (F+1) cc
      ((SExpr.var "u").xor (SExpr.var "w")))) 0 = f3 A := by
    rw [hf3A]
    simp only [SExpr.evalF, hlu, hlw]
    rw [rt, rt, rt]
    exact Nat.testBit_xor _ _ _
  have eb : Nat.testBit (toN (SExpr.evalF primerDefs (F+1) cc
      ((SExpr.var "v").xor (SExpr.var "w")))) 0 = f3 B := by
    rw [hf3B]
    simp only [SExpr.evalF, hlv, hlw]
    rw [rt, rt, rt]
    exact Nat.testBit_xor _ _ _
  have ec : Nat.testBit (toN (SExpr.evalF primerDefs (F+1) cc
      (SExpr.app "maj3" [.var "u", .var "v", .var "w"]))) 0 = f3 CIN := by
    rw [hf3C, maj3_value F cc ju jv jw hlu hlv hlw]
    have cu : ju = 0 ∨ ju = 1 := by omega
    have cv : jv = 0 ∨ jv = 1 := by omega
    have cw : jw = 0 ∨ jw = 1 := by omega
    rcases cu with rfl|rfl <;> rcases cv with rfl|rfl <;> rcases cw with rfl|rfl <;> decide
  rw [ea, eb, ec]
  have p0 : BaseUCom.proj A dim (f3 A) * f_to_vec dim f3 = f_to_vec dim f3 :=
    f_to_vec_proj_eq dim A hAd _ f3 rfl
  have p1 : BaseUCom.proj B dim (f3 B) * f_to_vec dim f3 = f_to_vec dim f3 :=
    f_to_vec_proj_eq dim B hBd _ f3 rfl
  have p2 : BaseUCom.proj CIN dim (f3 CIN) * f_to_vec dim f3 = f_to_vec dim f3 :=
    f_to_vec_proj_eq dim CIN hCd _ f3 rfl
  calc (BaseUCom.proj A dim (f3 A) * BaseUCom.proj B dim (f3 B) * BaseUCom.proj CIN dim (f3 CIN))
        * (f_to_vec dim f3 * (f_to_vec dim f3)ᴴ)
      = BaseUCom.proj A dim (f3 A) * (BaseUCom.proj B dim (f3 B)
          * (BaseUCom.proj CIN dim (f3 CIN) * f_to_vec dim f3)) * (f_to_vec dim f3)ᴴ := by
        simp [Matrix.mul_assoc]
    _ = f_to_vec dim f3 * (f_to_vec dim f3)ᴴ := by rw [p2, p1, p0]

/-! ## §9 ★★★★★★ THE FIRST **PHASE** ROW — `kickbackCX`, through Rail §14

★ Every row above is a BASIS row: `assumes` and `ensures` are both computational-basis writers and
`specTriple_of_basis_relabel` carries them.  `kickbackCX` is the corpus's smallest row that is NOT —
its `assumes` carries a `|−⟩` and its `ensures` carries a `(-1)^v` — so it lands in `specTriple`'s
state-EQUALITY arm and needs Rail §14's `specTriple_of_phase_eigen` instead.

★ IT IS THE RIGHT FIRST ONE.  Its BODY is a single `CX`, already basis-reachable, so the CIRCUIT
half is free and the entire row is the phase argument.  The survey
(`scripts/survey_basis_rows.py`) marks it blocked on `NONBASIS-KET` alone, with no
`NONBASIS-GATE` — the only two blocks in the corpus with that signature are this one and
`djOracle`.

★ THE ROW OWES THREE THINGS, and none is matrix algebra:
  1. the parse pins — all `rfl`, so a drifting `.prog` moves them;
  2. the EIGENVECTOR fact — Rail §14b `cx_minus_eigen`, applied verbatim;
  3. the VALUE step — that the parsed scalar `(-1)^v` IS that eigenvalue.  This is where the
     block's `∀ v < 2` binder earns its keep: `(-1)^v = ±1` matches `Nat.testBit v 0` only
     because `v < 2`, and at `v = 2` the two genuinely diverge. -/

qparmspec_def kickbackCXReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "kickbackCX"

/-- ★★★ **`kickbackCX`'s BODY IS `CX(ctl, tgt)`** — from the FILE. -/
theorem kickbackCX_body :
    (primerGadgets.find? (fun d => d.name == "kickbackCX")).map GadgetDef.body
      = some (Circ.CX (.var "ctl") (.var "tgt")) := rfl

theorem kickbackCX_binders : kickbackCXReq.binders = [("v", some (.lit 2))] := rfl

/-- ★★★ **`assumes` IS `|v⟩_q[ctl] ⊗ |−⟩_q[tgt]`** — and the right leaf is a `ketMinus`, which is
    precisely why `isBasisWriter` is false and the basis driver cannot reach this row. -/
theorem kickbackCX_assumes : kickbackCXReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "v") (.one .q (.var "ctl")))
                                (.ketMinus (.one .q (.var "tgt")))) } := rfl

/-- ★★★★★ **`ensures` IS THE SAME WRITER, TIMES `(-1)^v`** — a `Ket.smul`, so `Assertion.asWriter`
    is `none` and `specTriple` takes the state-EQUALITY branch.  ⚠ `(-1)^v` parses to
    `.pow (.neg (.lit 1)) (.var "v")`, and `SExpr.evalF`'s `.pow` arm is an INTEGER `zpow`
    (`QParamExpr.lean:394`), not a complex `cpow` — so there is no branch cut anywhere here. -/
theorem kickbackCX_ensures : kickbackCXReq.ensures
    = some { ket := .smul (.pow (.neg (.lit 1)) (.var "v"))
               (.w (.tensor (.ketE (.var "v") (.one .q (.var "ctl")))
                            (.ketMinus (.one .q (.var "tgt"))))) } := rfl

/-- …and therefore the `ensures` is NOT a writer, so the equality branch is the one that fires. -/
theorem kickbackCX_ensures_is_not_a_writer :
    (kickbackCXReq.ensures.bind
      FormalRV.QParamSpec.QParamSpec.Meaning.Assertion.asWriter).isSome = false := rfl

/-- ★★★ **…AND IT LOWERS TO ONE CNOT.** -/
theorem kickbackCX_lower (dim C T off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("ctl",C),("tgt",T)]
        (Circ.call "kickbackCX" [GExpr.var "ctl", GExpr.var "tgt"] MapExpr.idM)).toBaseCom
          [] dim [("ctl",C),("tgt",T)] off
      = some (Com.embedU (BaseUCom.CNOT (off+C) (off+T))) := rfl

/-- ★★★★★ **THE VALUE STEP — `(-1)^v` IS THE KICKBACK SIGN, and ONLY because `v < 2`.**

`cx_minus_eigen` hands back `if <control bit> then -1 else 1`; the corpus writes `(-1)^v`.  They
agree exactly on the binder's range.  ⚠ At `v = 2` they diverge (`(-1)^2 = 1`, `testBit 2 0 =
false` — agreeing by luck) and at `v = 3` they agree again; the pattern is `v % 2`, so this is a
statement about the BINDER, not an identity. -/
theorem neg_one_pow_eq_testBit (jv : Nat) (h : jv < 2) :
    (-1 : ℂ) ^ (jv : ℤ) = if Nat.testBit jv 0 then (-1 : ℂ) else 1 := by
  interval_cases jv <;> norm_num

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ★★★★★★ **`kickbackCX` MEETS ITS SPEC — the corpus's first PHASE row, PROVED.**

`CX` into a `|−⟩` target does not entangle: it multiplies the state by `(-1)^{control}` and leaves
it otherwise alone.  Rail §14b `cx_minus_eigen` IS that fact on the parse, Rail §14
`specTriple_of_phase_eigen` turns an eigenvector into the triple, and the only work left in the row
is matching the parsed scalar to the parsed eigenvalue.

★ The hypotheses are exactly the block's own `requires` (`ctl < dim ∧ tgt < dim ∧ ctl ≠ tgt`);
`hC`/`hT` merely NAME what the context reads the two wire variables as, as `deferMz_correct`'s
do. -/
theorem kickbackCX_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim C T : Nat)
    (hC : ∀ z : ℂ, toN (SExpr.evalF de fuel (c.withVar "v" z) (SExpr.var "ctl")) = C)
    (hT : ∀ z : ℂ, toN (SExpr.evalF de fuel (c.withVar "v" z) (SExpr.var "tgt")) = T)
    (hCd : C < dim) (hTd : T < dim) (hne : C ≠ T) :
    specTriple kickbackCXReq de fuel c dim (Com.embedU (BaseUCom.CNOT C T)) := by
  refine specTriple_of_phase_eigen kickbackCXReq de fuel c dim _ _ _
    kickbackCX_assumes kickbackCX_ensures ?_
  rw [kickbackCX_binders]
  intro jv hjv
  rw [show toN (SExpr.evalF de fuel c (SExpr.lit 2)) = 2 from by
        simp [SExpr.evalF, toN, toI]] at hjv
  set cc := c.withVar "v" (jv : ℂ) with hcc
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  have ri : ∀ n : Nat, toI ((n : ℂ)) = (n : ℤ) := by intro n; simp [toI]
  have hv : SExpr.evalF de fuel cc (SExpr.var "v") = (jv : ℂ) := by
    simp only [SExpr.evalF, hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  -- the CONTROL's bit, as the parse writes it
  have hbas : basisOf de fuel cc (Writer.ketE (.var "v") (.one .q (.var "ctl")))
      (fun _ => false) C = Nat.testBit jv 0 := by
    have hw : Band.wires de fuel cc (Band.one Space.q (SExpr.var "ctl")) = [C] := by
      simp [Band.wires, hcc, hC]
    simp [basisOf, writeBits, hw, hv, rt, List.zipIdx, setAt]
  -- the EIGENVECTOR fact, from Rail §14b
  have heig := cx_minus_eigen de fuel cc dim
      (Writer.ketE (.var "v") (.one .q (.var "ctl"))) rfl (SExpr.var "tgt") C
      hCd (by rw [hT]; exact hTd) (by rw [hT]; exact hne)
  rw [hT] at heig
  -- ⚠ the residual `underBinders … []` is DEFINITIONALLY the body, but `rw` is syntactic and
  -- cannot see through it.  `show` is what strips it.
  show uc_eval (BaseUCom.CNOT C T)
        * Ket.toVec de fuel cc dim (.w (.tensor (.ketE (.var "v") (.one .q (.var "ctl")))
                                                (.ketMinus (.one .q (.var "tgt")))))
      = SExpr.evalF de fuel cc ((SExpr.lit 1).neg.pow (SExpr.var "v"))
        • Ket.toVec de fuel cc dim (.w (.tensor (.ketE (.var "v") (.one .q (.var "ctl")))
                                                (.ketMinus (.one .q (.var "tgt")))))
  rw [heig, hbas]
  -- the VALUE step: the parsed `(-1)^v` IS that sign
  congr 1
  simp only [SExpr.evalF, hv, ri, Nat.cast_one]
  exact (neg_one_pow_eq_testBit jv hjv).symm

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `kickbackCX_correct`'s five hypotheses are inhabited — at
    `dim = 2`, `ctl = 0`, `tgt = 1`, the smallest instance the gadget's own
    `[q: max(ctl, tgt) + 1]` width admits.  Without this the row could be a theorem about an empty
    hypothesis set (`unsatisfiable-hypothesis-passes-every-gate`). -/
theorem kickbackCX_row_is_satisfiable (de : DefEnv) (fuel : Nat) :
    specTriple kickbackCXReq de fuel
      { vars := [("ctl", (0 : ℂ)), ("tgt", (1 : ℂ))] } 2
      (Com.embedU (BaseUCom.CNOT 0 1)) :=
  kickbackCX_correct de fuel _ 2 0 1
    (fun z => by simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toN, toI])
    (fun z => by simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toN, toI])
    (by omega) (by omega) (by omega)


/-! ## §10 ★★★★★★ `djOracle` — THE CIRCUIT HALF, AND THE PARSE **IS** DJ's HAND-WRITTEN ORACLE

★★ **MEASURED, NOT ASSUMED.**  `01_primer.prog`'s `djOracle` body is written

    for 0 ≤ i < n:
      if (a >> i) % 2 = 1:
        CX(i, n)

and the parser turns `(a >> i) % 2 = 1` into `GPred.testBit` — so the parse is

    forRange "i" 0 (var "n") (ite (testBit (var "a") (var "i")) (CX (var "i") (var "n")) skip)

which is CHARACTER-IDENTICAL to `FormalRV.QParamSpec.DJ.djOracle_defines`' hand-written body.
The corpus gadget and the shipped DJ lane are the same circuit, and `djOracle_defines_corpus`
says so by `rfl` rather than by comment.

★ WHAT THIS BUYS.  `djOracle`'s row is one of only two blocks in the corpus blocked on
`NONBASIS-KET` alone (the other is `kickbackCX`, closed in §9), so its CIRCUIT obligation is the
whole non-mathematical half of the row.  It is discharged here; what remains is the EIGENVALUE, and
that is stated precisely at the end of this section.

⚠ The proof is `DJ.djOracle_lower_eq`'s, transplanted — NOT re-derived.  The only difference is the
gadget environment (`primerGadgets` vs `djGenv`); every step is the same. -/

qparmspec_def djOracleReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "djOracle"

/-- ★★★ **THE CORPUS'S `djOracle` IS DJ's `djOracle`** — same params, same body, by `rfl`. -/
theorem djOracle_defines_corpus :
    ∃ d : GadgetDef, GadgetEnv.find primerGadgets "djOracle" = some d
      ∧ d.params = ["n", "a"]
      ∧ d.body = Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.ite (GPred.testBit (.var "a") (.var "i"))
            (Circ.CX (.var "i") (.var "n")) Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★★★★ **…AND IT LOWERS TO THE CNOT CASCADE**, one `CX(k, n)` exactly where bit `k` of the
    secret is set.  This is the row's CIRCUIT obligation, ∀ `dim`, ∀ `env`, ∀ `off`. -/
theorem djOracle_lower (dim : Nat) (env : VarEnv) (f : Nat) (nE aE : GExpr) (off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] (f + 4) env
        (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off
      = some ((List.range (nE.eval env [])).foldl
          (fun acc k => Com.useq acc
            (if (aE.eval env []).testBit (0 + k)
             then Com.embedU (BaseUCom.CNOT (off + (0 + k)) (off + nE.eval env []))
             else Com.cskip)) Com.cskip) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := djOracle_defines_corpus
  show ((FormalRV.QParam.elabAt primerGadgets [] (f + 1 + 1 + 1 + 1) env
      (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off) = _
  rw [FormalRV.QParam.elab_call_idM primerGadgets [] (f + 1 + 1 + 1) env hfind [nE, aE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((FormalRV.QParam.elabAt primerGadgets [] (f + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.ite (GPred.testBit (.lit (aE.eval env [])) (.var "i"))
          (Circ.CX (.var "i") (.lit (nE.eval env []))) Circ.skip))).toBaseCom [] dim env off) = _
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParamSpec.DJ.lower_unrollAsc_eq (fun k => by
    rw [FormalRV.QParam.elab_ite]
    by_cases hb : (aE.eval env []).testBit (0 + k)
    · rw [show (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
            (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = true from by
        show Nat.testBit (aE.eval env []) (0 + k) = true
        exact hb]
      rw [if_pos rfl, if_pos hb, FormalRV.QParam.elab_CX]
      rfl
    · rw [show (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
            (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = false from by
        show Nat.testBit (aE.eval env []) (0 + k) = false
        simpa using hb]
      rw [if_neg (by simp), if_neg hb, FormalRV.QParam.elab_skip]
      rfl) _

/-- ★★★ the spec side, pinned.  ⚠ `assumes`' LEFT leaf is a RANGE band `q[0,n)`, not the `.one`
    band `kickbackCX` had — `isBasisWriter` is still true of it, so Rail §14b `toVec_tensor_minus`
    applies unchanged and the `|−⟩` normalisation is already paid for. -/
theorem djOracle_assumes : djOracleReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "x") (.range .q (.lit 0) (.var "n")))
                                (.ketMinus (.one .q (.var "n")))) } := rfl

theorem djOracle_ensures : djOracleReq.ensures
    = some { ket := .smul (.pow (.neg (.lit 1)) (.app "djF" [.var "n", .var "a", .var "x"]))
               (.w (.tensor (.ketE (.var "x") (.range .q (.lit 0) (.var "n")))
                            (.ketMinus (.one .q (.var "n"))))) } := rfl

/-! ### §10b ★★★★★★ THE VALUE STEP — the parsed `djF` IS `maskParity`, **WHILE THE FUEL LASTS**

⚠⚠ **`djF` IS A RECURSIVE `define`, AND `.app` IS THE ONLY FUEL-CONSUMING ARM OF `SExpr.evalF`.**
`collectDefines` folds the corpus's two equations

    define djF(0, a, x)   = 0
    define djF(k+1, a, x) = (bit(a, k) * bit(x, k)) ⊕ djF(k, a, x)

into ONE `Defn` with `params = ["k","a","x"]` and body
`iteCmp .eq (var "k") (lit 0) (lit 0) (…)`, spending one fuel unit per level.  So a `∀ N` claim
about `djF(N,a,x)` is **FALSE past the fuel** — it silently bottoms out at `0`
(`recursive-defines-are-fuel-bounded`).

★ **THE BOUND IS THEREFORE IN THE STATEMENT, NOT IN A COMMENT.**  `N < F` is a hypothesis, and
`djF_eq_maskParity_needs_the_fuel` below is the REFUTATION at `N = F` — proof that the side
condition is doing work rather than decorating the theorem. -/

/-- ★★★★★ **THE PARSED `djF` IS `CorpusRail.maskParity`.**  Both sides are the same XOR-parity;
    this says the `.prog`'s recursion and the Lean function agree, so the row's `ensures` scalar is
    matched against the FILE and not against a remembered formula. -/
theorem primer_bit_lookup : primerDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem djF_lookup : primerDefs.find? (fun p => p.1 == "djF")
    = some ("djF", { params := ["k","a","x"],
                     body := SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
                       (SExpr.xor
                         (SExpr.mul (.app "bit" [.var "a", .sub (.var "k") (.lit 1)])
                                    (.app "bit" [.var "x", .sub (.var "k") (.lit 1)]))
                         (.app "djF" [.sub (.var "k") (.lit 1), .var "a", .var "x"])) }) := rfl

/-- the `djF` body, named once so the three places that mention it cannot drift apart. -/
private abbrev djFBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
    (SExpr.xor
      (SExpr.mul (.app "bit" [.var "a", .sub (.var "k") (.lit 1)])
                 (.app "bit" [.var "x", .sub (.var "k") (.lit 1)]))
      (.app "djF" [.sub (.var "k") (.lit 1), .var "a", .var "x"]))

/-- ★ one `djF` level, at the SAME shape as `maj3_unfold` — SExpr arguments, so the `rfl` that
    closes it is the one `maj3_unfold` already proved works. -/
theorem djF_unfold (F : Nat) (c : Ctx) (kE aE xE : SExpr) :
    SExpr.evalF primerDefs (F+1) c (SExpr.app "djF" [kE, aE, xE])
      = SExpr.evalF primerDefs F
          { c with vars := [("k", SExpr.evalF primerDefs F c kE),
                            ("a", SExpr.evalF primerDefs F c aE),
                            ("x", SExpr.evalF primerDefs F c xE)] ++ c.vars }
          djFBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [djF_lookup]
  rfl

/-- the three parameter lookups in the callee's context — `rfl`, as `majctx_*` are. -/
theorem djctx_k (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("k",p),("a",q),("x",r)] ++ c.vars } : Ctx).lookupVar "k" = p := rfl
theorem djctx_a (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("k",p),("a",q),("x",r)] ++ c.vars } : Ctx).lookupVar "a" = q := rfl
theorem djctx_x (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("k",p),("a",q),("x",r)] ++ c.vars } : Ctx).lookupVar "x" = r := rfl

theorem djF_eq_maskParity (A X : Nat) :
    ∀ N F, N < F → ∀ c : Ctx,
      SExpr.evalF primerDefs F c (SExpr.app "djF" [.lit N, .lit A, .lit X])
        = (((if CorpusRail.maskParity A (fun k => Nat.testBit X k) N then 1 else 0 : Nat)) : ℂ) := by
  intro N
  induction N with
  | zero =>
      intro F hF c
      obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
      rw [djF_unfold, valN_lit primerDefs f c 0]
      refine valN_iteCmp_eq primerDefs f _ _ _ _ _ 0 0 _
        (valN_var _ _ _ _ _ (djctx_k c _ _ _)) (valN_lit _ _ _ _)
        (fun _ => valN_lit _ _ _ _) (fun h => absurd rfl h)
  | succ N ih =>
      intro F hF c
      obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
      have hNf : N < f := by omega
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [djF_unfold, valN_lit primerDefs (g+1) c (N+1), valN_lit primerDefs (g+1) c A,
          valN_lit primerDefs (g+1) c X]
      set c' : Ctx := { c with vars := [("k", ((N+1 : Nat) : ℂ)), ("a", ((A : Nat) : ℂ)),
                                        ("x", ((X : Nat) : ℂ))] ++ c.vars } with hc'
      -- ★ the three parameters, at ANY fuel: `evalF` of a `var` never consumes fuel, and the
      --   recursive call below reads them one level DOWN.
      have hk : ∀ F', SExpr.evalF primerDefs F' c' (SExpr.var "k") = ((N+1 : Nat) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ (djctx_k c _ _ _)
      have ha : ∀ F', SExpr.evalF primerDefs F' c' (SExpr.var "a") = ((A : Nat) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ (djctx_a c _ _ _)
      have hx : ∀ F', SExpr.evalF primerDefs F' c' (SExpr.var "x") = ((X : Nat) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ (djctx_x c _ _ _)
      have hkm : ∀ F', SExpr.evalF primerDefs F' c' ((SExpr.var "k").sub (SExpr.lit 1))
          = ((N : Nat) : ℂ) := by
        intro F'
        simpa using
          valN_sub primerDefs F' c' _ _ (N+1) 1 (hk F') (valN_lit _ _ _ _) (by omega)
      refine valN_iteCmp_eq primerDefs (g+1) c' _ _ _ _ (N+1) 0 _ (hk _) (valN_lit _ _ _ _)
        (fun h => absurd h (by omega)) (fun _ => ?_)
      -- the STEP branch: `(bit a (k-1) * bit x (k-1)) ⊕ djF (k-1) a x`
      have hbA : SExpr.evalF primerDefs (g+1) c'
            (.app "bit" [.var "a", (SExpr.var "k").sub (SExpr.lit 1)])
          = ((CorpusRail.bitN A N : Nat) : ℂ) :=
        CorpusRail.bit_value_gen primerDefs primer_bit_lookup g c' _ _ A N (ha g) (hkm g)
      have hbX : SExpr.evalF primerDefs (g+1) c'
            (.app "bit" [.var "x", (SExpr.var "k").sub (SExpr.lit 1)])
          = ((CorpusRail.bitN X N : Nat) : ℂ) :=
        CorpusRail.bit_value_gen primerDefs primer_bit_lookup g c' _ _ X N (hx g) (hkm g)
      -- ⚠ THE FUEL IS SPENT HERE.  The recursive call runs at `g`, one below this level, which is
      --   exactly why the theorem carries `N < F` and cannot be stated without it.
      have hrec : SExpr.evalF primerDefs (g+1) c'
            (.app "djF" [(SExpr.var "k").sub (SExpr.lit 1), .var "a", .var "x"])
          = (((if CorpusRail.maskParity A (fun k => Nat.testBit X k) N
                then 1 else 0 : Nat)) : ℂ) := by
        rw [djF_unfold, hkm g, ha g, hx g,
            ← valN_lit primerDefs g c' N, ← valN_lit primerDefs g c' A,
            ← valN_lit primerDefs g c' X, ← djF_unfold]
        exact ih (g+1) hNf c'
      rw [valN_xor primerDefs (g+1) c' _ _ _ _
            (valN_mul primerDefs (g+1) c' _ _ _ _ hbA hbX) hrec]
      congr 1
      simp only [CorpusRail.maskParity, CorpusRail.bitN]
      by_cases h1 : Nat.testBit A N <;> by_cases h2 : Nat.testBit X N <;>
        by_cases h3 : CorpusRail.maskParity A (fun k => Nat.testBit X k) N <;>
        simp [h1, h2, h3] <;> decide

/-- ⚠⚠ **THE FUEL SIDE CONDITION IS NOT DECORATION — HERE IS THE REFUTATION AT `N = F`.**

At `N = F = 1` the parsed `djF(1,1,1)` evaluates to `0` while the parity it is supposed to compute
is `1`: the recursive `.app` hits `| 0, _, .app _ _ => 0` and the whole thing silently bottoms out.
That is the `recursive-defines-are-fuel-bounded` failure, exhibited rather than asserted — without
`N < F` the theorem above would be FALSE, and false quietly. -/
theorem djF_eq_maskParity_needs_the_fuel (c : Ctx) :
    SExpr.evalF primerDefs 1 c (SExpr.app "djF" [.lit 1, .lit 1, .lit 1]) = 0
      ∧ CorpusRail.maskParity 1 (fun k => Nat.testBit 1 k) 1 = true := by
  refine ⟨?_, by simp [CorpusRail.maskParity]⟩
  rw [djF_unfold]
  norm_num [djFBody, SExpr.evalF, cmpHolds, Ctx.lookupVar, toN, toI]

/-! ### §10c ★★★★★★ `djOracle` MEETS ITS SPEC — the corpus's second PHASE row -/

theorem djOracle_binders :
    djOracleReq.binders = [("x", some (.pow (.lit 2) (.var "n")))] := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ★★★★★★ **THE DEUTSCH–JOZSA ORACLE MEETS ITS SPEC, ∀ `dim`, ∀ `n`, ∀ secret `a`.**

The oracle writes `(-1)^{a·x}` onto a basis input band with the target in `|−⟩`, and leaves the
state otherwise alone.  Three facts and no matrix algebra:

  * Rail §14c `cnotCascade_minusAt` — the CNOT cascade's EIGENVALUE, and the extracted unitary;
  * Rail §9 `basisOf_range_eval` — what the parsed `|x⟩_q[0,n)` writes on each wire;
  * §10b `djF_eq_maskParity` — the parsed scalar IS that eigenvalue.

⚠ `N < F` is the FUEL bound `djF` forces, and `djF_eq_maskParity_needs_the_fuel` refutes the
theorem at `N = F`.  It is a real hypothesis, not a formality.

★ `hn`/`ha` are stated at EVERY fuel because a `var` lookup consumes none — and the recursive `djF`
call reads them one level down, where a fuel-`F`-only hypothesis would not reach. -/
theorem djOracle_correct (F : Nat) (c : Ctx) (dim N A : Nat)
    (hF : N < F) (hNd : N + 1 ≤ dim)
    (hn : ∀ (F' : Nat) (z : ℂ),
      SExpr.evalF primerDefs F' (c.withVar "x" z) (SExpr.var "n") = (N : ℂ))
    (ha : ∀ (F' : Nat) (z : ℂ),
      SExpr.evalF primerDefs F' (c.withVar "x" z) (SExpr.var "a") = (A : ℂ)) :
    specTriple djOracleReq primerDefs F c dim
      ((List.range N).foldl (fun acc k => Com.useq acc
          (if A.testBit k then Com.embedU (BaseUCom.CNOT k N) else Com.cskip)) Com.cskip) := by
  have hNdim : N < dim := by omega
  have hd : 0 < dim := by omega
  have hcell : ∀ k, k < N → k < dim ∧ k ≠ N := fun k hk => ⟨by omega, by omega⟩
  obtain ⟨F0, rfl⟩ : ∃ F0, F = F0 + 1 := ⟨F - 1, by omega⟩
  -- ★ the EXTRACTED unitary does not depend on the binder, so it is obtained once, outside.
  obtain ⟨u, hu, -⟩ :=
    CorpusRail.cnotCascade_minusAt dim N A hd hNdim (fun _ => false) N hcell
  refine CorpusRail.specTriple_of_phase_eigen_com djOracleReq primerDefs (F0+1) c dim hd _ u hu
    _ _ djOracle_assumes djOracle_ensures ?_
  rw [djOracle_binders]
  intro jx _
  set c' : Ctx := c.withVar "x" ((jx : Nat) : ℂ) with hc'
  have hxv : ∀ F', SExpr.evalF primerDefs F' c' (SExpr.var "x") = ((jx : Nat) : ℂ) := by
    intro F'; refine valN_var _ _ _ _ _ ?_; simp [hc', Ctx.withVar, Ctx.lookupVar]
  have hnN : toN (SExpr.evalF primerDefs (F0+1) c' (SExpr.var "n")) = N :=
    valN_toN (hn _ _)
  -- ★ the ASSUMES state, through Rail §14b
  have hpre : Ket.toVec primerDefs (F0+1) c' dim
        (.w (.tensor (.ketE (.var "x") (.range .q (.lit 0) (.var "n")))
                     (.ketMinus (.one .q (.var "n")))))
      = FormalRV.QParamSpec.DJ.minusAt dim N
          (basisOf primerDefs (F0+1) c'
            (Writer.ketE (.var "x") (.range .q (.lit 0) (.var "n"))) (fun _ => false)) := by
    rw [CorpusRail.toVec_tensor_minus primerDefs (F0+1) c' dim _ rfl (SExpr.var "n"), hnN]
  set g : BasisFn := basisOf primerDefs (F0+1) c'
      (Writer.ketE (.var "x") (.range .q (.lit 0) (.var "n"))) (fun _ => false) with hgdef
  -- ★ what the parsed band writes, below the band
  have hgk : ∀ k, k < N → g k = Nat.testBit jx k := by
    intro k hk
    rw [hgdef, CorpusRail.basisOf_range_eval primerDefs (F0+1) c' _ _ N jx k (hn _ _) (hxv _),
        if_pos hk]
  -- ★ the CASCADE's eigenvalue
  obtain ⟨u', hu', hact⟩ := CorpusRail.cnotCascade_minusAt dim N A hd hNdim g N hcell
  have huu : u' = u := Option.some_inj.mp (hu'.symm.trans hu)
  rw [huu] at hact
  -- ★ the PARSED scalar is that eigenvalue
  have hdjf : SExpr.evalF primerDefs (F0+1) c'
        (SExpr.app "djF" [.var "n", .var "a", .var "x"])
      = (((if CorpusRail.maskParity A (fun k => Nat.testBit jx k) N
            then 1 else 0 : Nat)) : ℂ) := by
    rw [djF_unfold, hn F0 _, ha F0 _, hxv F0,
        ← valN_lit primerDefs F0 c' N, ← valN_lit primerDefs F0 c' A,
        ← valN_lit primerDefs F0 c' jx, ← djF_unfold]
    exact djF_eq_maskParity A jx N (F0+1) hF c'
  have hpar : CorpusRail.maskParity A g N
      = CorpusRail.maskParity A (fun k => Nat.testBit jx k) N :=
    CorpusRail.maskParity_congr A g _ N hgk
  show uc_eval u * Ket.toVec primerDefs (F0+1) c' dim _
      = SExpr.evalF primerDefs (F0+1) c' _ • Ket.toVec primerDefs (F0+1) c' dim _
  rw [hpre, hact, hpar]
  congr 1
  symm
  rw [show SExpr.evalF primerDefs (F0+1) c'
          ((SExpr.lit 1).neg.pow (SExpr.app "djF" [.var "n", .var "a", .var "x"]))
        = (SExpr.evalF primerDefs (F0+1) c' (SExpr.lit 1).neg)
          ^ toI (SExpr.evalF primerDefs (F0+1) c'
              (SExpr.app "djF" [.var "n", .var "a", .var "x"]))
      from by conv_lhs => rw [SExpr.evalF]]
  rw [hdjf,
      show SExpr.evalF primerDefs (F0+1) c' (SExpr.lit 1).neg = (-1 : ℂ) from by
        rw [show SExpr.evalF primerDefs (F0+1) c' (SExpr.lit 1).neg
              = -(SExpr.evalF primerDefs (F0+1) c' (SExpr.lit 1))
            from by conv_lhs => rw [SExpr.evalF]]
        rw [valN_lit]; norm_num,
      show ∀ m : Nat, toI ((m : ℂ)) = (m : ℤ) from by intro m; simp [toI]]
  by_cases hp : CorpusRail.maskParity A (fun k => Nat.testBit jx k) N <;> simp [hp]

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `djOracle_correct`'s four hypotheses are inhabited — at
    `n = 1`, `a = 1`, `dim = 2`, `F = 2`.  ⚠ The secret is `1`, not `0`: at `a = 0` the cascade is
    all-`cskip` and the row would hold for the trivial reason, exercising neither the eigenvalue
    nor the fuel. -/
theorem djOracle_row_is_satisfiable :
    specTriple djOracleReq primerDefs 2
      { vars := [("n", ((1 : Nat) : ℂ)), ("a", ((1 : Nat) : ℂ))] } 2
      ((List.range 1).foldl (fun acc k => Com.useq acc
          (if (1 : Nat).testBit k then Com.embedU (BaseUCom.CNOT k 1) else Com.cskip))
        Com.cskip) :=
  djOracle_correct 2 _ 2 1 1 (by omega) (by omega)
    (fun _ _ => by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
    (fun _ _ => by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])

/-! ## §11 ★★★★★★ `nparH` — THE FIRST **Σ** ROW -/

qparmspec_def nparHReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "nparH"

/-- ★★★ **`nparH`'s BODY IS `Ex1.hLayer`** — the corpus gadget and the shipped H-band example are
    the same term. -/
theorem nparH_body :
    (primerGadgets.find? (fun d => d.name == "nparH")).map GadgetDef.body
      = some (FormalRV.QParam.Ex1.hLayer "base" "n" "i") := rfl

theorem nparH_binders : nparHReq.binders = [] := rfl

theorem nparH_assumes : nparHReq.assumes
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") (.add (.var "base") (.var "n")))) } := rfl

theorem nparH_ensures : nparHReq.ensures
    = some { ket := (Ket.sum "x" (.pow (.lit 2) (.var "n"))
        (.smul (.div (.lit 1) (.sqrt (.pow (.lit 2) (.var "n"))))
          (.w (.ketE (.var "x")
            (.range .q (.var "base") (.add (.var "base") (.var "n"))))))) } := rfl

/-- ★★★★★ **…AND IT LOWERS TO `Ex1.hBandCom`** — `hLayer_lowers` applied to the corpus's own
    parsed body.  Nothing is re-derived: `nparH_body` says the parse IS `hLayer`, and the shipped
    example says `hLayer` lowers to `hBandCom`. -/
theorem nparH_lower (dim base n f : Nat) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt primerGadgets [] (f + 2) [("base", base), ("n", n)]
          (FormalRV.QParam.Ex1.hLayer "base" "n" "i"))
        [("base", base), ("n", n)] 0
      = some (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  FormalRV.QParam.Ex1.hLayer_lowers primerGadgets [] f dim [("base", base), ("n", n)]
    "base" "n" "i" (by decide) base n rfl rfl

-- ⚠ `foldl_setAt_false` MOVED to `CorpusRail` §14d — `50_Shor` needs it too.

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ★★★★★★ **`nparH` MEETS ITS SPEC — the corpus's first Σ ROW.**

`H` on every wire of `q[base, base+n)` takes `|0…0⟩` to the uniform superposition.  The whole row
is Rail §14d's `specTriple_of_hband` at this file's block: the mathematics is
`Ex1.bandMat_on_zeros_norm`, the parse-to-state join is `toVec_uniform_band`, and neither is
re-derived here.

⚠ `50_Shor.prog` declares the SAME block with binder `v` instead of `x`, which is why the driver is
parametric in the binder name and lives in Rail (`prove-parametrically-never-instantiate`).

★ `nparH` has NO block binders — the `x` is bound by the `Σ` INSIDE the ket, which is why the band
hypotheses are stated under `c.withVar "x" z` and `hfit` is not. -/
theorem nparH_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim base n : Nat)
    (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple nparHReq de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  CorpusRail.specTriple_of_hband nparHReq de F c dim "x" (.var "base") (.var "n") base n
    nparH_binders nparH_assumes nparH_ensures hfit hB hH hbnd hS

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `nparH_correct` carries FOUR evaluation hypotheses, and the
    normalisation one (`hS`, which must produce `1/√(2ⁿ)` through `SExpr.evalF`'s `.re`-taking
    `sqrt` arm) is exactly the kind that can be quietly unsatisfiable.  At `base = 0`, `n = 1`,
    `dim = 1` all four are discharged, so the row is a theorem about an inhabited hypothesis set. -/
theorem nparH_row_is_satisfiable (de : DefEnv) (F : Nat) :
    specTriple nparHReq de F
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      (FormalRV.QParam.Ex1.hBandCom 1 0 1) := by
  refine nparH_correct de F _ 1 0 1 (by omega) ?_ ?_ ?_ ?_
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine valN_add _ _ _ _ _ 0 1 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.lookupVar]
  · intro z
    set cc : Ctx :=
      ({ vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } : Ctx).withVar "x" z with hcc
    have hp : SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ 1 : Nat) : ℂ) := by
      refine valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) ?_
      refine valN_var _ _ _ _ _ ?_; rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    -- ⚠ `.div`/`.sqrt` need `conv_lhs => rw [SExpr.evalF]`; `show` cannot see through them.
    rw [show SExpr.evalF de F cc ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          = SExpr.evalF de F cc (SExpr.lit 1)
            / SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
        from by conv_lhs => rw [SExpr.evalF]]
    rw [valN_lit,
        show SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
            = ((Real.sqrt (SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n"))).re : ℝ) : ℂ)
          from by conv_lhs => rw [SExpr.evalF],
        hp]
    norm_num

/-! ## §12 ★★★★★★ `hLayerCollapsed` — a Σ with a RELATIVE PHASE

⚠ This is NOT `nparH` again.  `nparH`'s Σ is a UNIFORM superposition over a band and §14d maps it
onto `Ex1.uniformBand`.  This one is `n` `H`s on ONE wire, and its `ensures` carries `hIter`, whose
odd branch is `(-1)^(v*b)/√2` — a RELATIVE phase inside the Σ, which the density genuinely sees.

★ The mathematics is `H² = I`: the whole claim is that `H^n` is `I` at even `n` and `H` at odd `n`,
and `hIter` is exactly that case split written in the `.prog`. -/

qparmspec_def hLayerReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog"
  for "hLayerCollapsed"

theorem hLayer_binders : hLayerReq.binders = [("v", some (.lit 2))] := rfl

theorem hLayer_assumes : hLayerReq.assumes
    = some { ket := .w (.ketE (.var "v") (.one .q (.var "base"))) } := rfl

theorem hLayer_ensures : hLayerReq.ensures
    = some { ket := (Ket.sum "b" (.lit 2)
        (.smul (.app "hIter" [.var "n", .var "v", .var "b"])
          (.w (.ketE (.var "b") (.one .q (.var "base")))))) } := rfl

/-- ★★★ **`hLayerCollapsed`'s BODY IS `n` `H`s ON THE SAME WIRE** — note `H(base)`, not
    `H(base+i)`: the loop binder does not reach the gate. -/
theorem hLayer_body :
    (primerGadgets.find? (fun d => d.name == "hLayerCollapsed")).map GadgetDef.body
      = some (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "base"))) := rfl

/-- …and it lowers to `n` copies of the SAME `embedU`. -/
theorem hLayer_lower (dim : Nat) (env : VarEnv) (g off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] (g + 2) env
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "base")))).toBaseCom [] dim env off
      = some ((List.range ((GExpr.var "n").eval env [])).foldl
          (fun acc _ => Com.useq acc
            (Com.embedU (BaseUCom.H (off + (GExpr.var "base").eval env [])))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParamSpec.DJ.lower_unrollAsc_eq (fun k => by
    rw [FormalRV.QParam.elab_H]; rfl) _

/-! ### §12b THE VALUE STEP — the parsed `hIter` IS the parity case split

`hIter` is NOT recursive (unlike `djF`), so there is no fuel bound to carry — but it CALLS
`delta`, so it costs two `.app` levels rather than one.  That is why the statements below are at
`F + 2`. -/

private abbrev hIterBody : SExpr :=
  .add (.mul (.sub (.lit 1) (.mod (.var "n") (.lit 2)))
             (.app "delta" [.var "b", .var "v"]))
       (.mul (.mod (.var "n") (.lit 2))
             (.div (.pow (.neg (.lit 1)) (.mul (.var "v") (.var "b")))
                   (.sqrt (.lit 2))))

theorem hIter_lookup : primerDefs.find? (fun p => p.1 == "hIter")
    = some ("hIter", { params := ["n", "v", "b"], body := hIterBody }) := rfl

theorem delta_lookup : primerDefs.find? (fun p => p.1 == "delta")
    = some ("delta", { params := ["x", "y"],
                       body := SExpr.iteCmp CmpOp.eq (.var "x") (.var "y") (.lit 1) (.lit 0) }) :=
  rfl

theorem hIter_unfold (F : Nat) (c : Ctx) (nE vE bE : SExpr) :
    SExpr.evalF primerDefs (F + 1) c (SExpr.app "hIter" [nE, vE, bE])
      = SExpr.evalF primerDefs F
          { c with vars := [("n", SExpr.evalF primerDefs F c nE),
                            ("v", SExpr.evalF primerDefs F c vE),
                            ("b", SExpr.evalF primerDefs F c bE)] ++ c.vars }
          hIterBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hIter_lookup]
  rfl

theorem delta_unfold (F : Nat) (c : Ctx) (xE yE : SExpr) :
    SExpr.evalF primerDefs (F + 1) c (SExpr.app "delta" [xE, yE])
      = SExpr.evalF primerDefs F
          { c with vars := [("x", SExpr.evalF primerDefs F c xE),
                            ("y", SExpr.evalF primerDefs F c yE)] ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "x") (.var "y") (.lit 1) (.lit 0)) := by
  conv_lhs => rw [SExpr.evalF]
  rw [delta_lookup]
  rfl

theorem hctx_n (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("n",p),("v",q),("b",r)] ++ c.vars } : Ctx).lookupVar "n" = p := rfl
theorem hctx_v (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("n",p),("v",q),("b",r)] ++ c.vars } : Ctx).lookupVar "v" = q := rfl
theorem hctx_b (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("n",p),("v",q),("b",r)] ++ c.vars } : Ctx).lookupVar "b" = r := rfl

/-- ★★★★★ **`delta` IS THE KRONECKER DELTA**, over any argument expressions with known values. -/
theorem delta_value_gen (F : Nat) (c : Ctx) (xE yE : SExpr) (x y : Nat)
    (hx : SExpr.evalF primerDefs F c xE = (x : ℂ))
    (hy : SExpr.evalF primerDefs F c yE = (y : ℂ)) :
    SExpr.evalF primerDefs (F + 1) c (SExpr.app "delta" [xE, yE])
      = (if x = y then (1 : ℂ) else 0) := by
  rw [delta_unfold, hx, hy]
  refine (valN_iteCmp_eq primerDefs F _ _ _ _ _ x y (if x = y then 1 else 0)
    (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
    (fun h => by rw [if_pos h]; exact valN_lit _ _ _ _)
    (fun h => by rw [if_neg h]; exact valN_lit _ _ _ _)).trans ?_
  by_cases h : x = y <;> simp [h]

theorem delta_value (F : Nat) (c : Ctx) (x y : Nat) :
    SExpr.evalF primerDefs (F + 1) c (SExpr.app "delta" [.lit x, .lit y])
      = (if x = y then (1 : ℂ) else 0) :=
  delta_value_gen F c _ _ x y (valN_lit _ _ _ _) (valN_lit _ _ _ _)

/-- ★★★★★★ **THE PARSED `hIter` IS THE PARITY CASE SPLIT — stated as the FILE writes it.**

No case analysis here: the theorem is the `.prog` expression with its three sub-values named, so a
row that consumes it does the splitting.  ⚠ Two `.app` levels (`hIter` calls `delta`), hence
`F + 2`; but `hIter` is NOT recursive, so unlike `djF` there is no fuel BOUND to carry. -/
theorem hIter_value_gen (F : Nat) (c : Ctx) (nE vE bE : SExpr) (N v b : Nat)
    (hnE : SExpr.evalF primerDefs (F + 1) c nE = ((N : Nat) : ℂ))
    (hvE : SExpr.evalF primerDefs (F + 1) c vE = ((v : Nat) : ℂ))
    (hbE : SExpr.evalF primerDefs (F + 1) c bE = ((b : Nat) : ℂ)) :
    SExpr.evalF primerDefs (F + 2) c (SExpr.app "hIter" [nE, vE, bE])
      = (1 - ((N % 2 : Nat) : ℂ)) * (if b = v then (1 : ℂ) else 0)
        + ((N % 2 : Nat) : ℂ)
          * (((-1 : ℂ) ^ ((v * b : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)) := by
  rw [hIter_unfold (F + 1) c, hnE, hvE, hbE]
  set c' : Ctx :=
    { c with vars := [("n", ((N : Nat) : ℂ)), ("v", ((v : Nat) : ℂ)), ("b", ((b : Nat) : ℂ))]
               ++ c.vars } with hc'
  -- ⚠ FUEL-GENERAL: `delta` is called one level down, so a fuel-`F+1`-only fact does not reach it.
  have hnv : ∀ G, SExpr.evalF primerDefs G c' (SExpr.var "n") = ((N : Nat) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ (hctx_n c _ _ _)
  have hvv : ∀ G, SExpr.evalF primerDefs G c' (SExpr.var "v") = ((v : Nat) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ (hctx_v c _ _ _)
  have hbv : ∀ G, SExpr.evalF primerDefs G c' (SExpr.var "b") = ((b : Nat) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ (hctx_b c _ _ _)
  have hmod : SExpr.evalF primerDefs (F + 1) c' ((SExpr.var "n").mod (SExpr.lit 2))
      = ((N % 2 : Nat) : ℂ) :=
    valN_mod primerDefs (F + 1) c' _ _ N 2 (hnv _) (valN_lit _ _ _ _) (by norm_num)
  have hdel : SExpr.evalF primerDefs (F + 1) c' (SExpr.app "delta" [.var "b", .var "v"])
      = (if b = v then (1 : ℂ) else 0) :=
    delta_value_gen F c' _ _ b v (hbv _) (hvv _)
  have hneg1 : SExpr.evalF primerDefs (F + 1) c' (SExpr.neg (SExpr.lit 1)) = (-1 : ℂ) := by
    rw [show SExpr.evalF primerDefs (F + 1) c' (SExpr.neg (SExpr.lit 1))
          = -(SExpr.evalF primerDefs (F + 1) c' (SExpr.lit 1))
        from by conv_lhs => rw [SExpr.evalF], valN_lit]
    norm_num
  have hexp : SExpr.evalF primerDefs (F + 1) c'
        ((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b")))
      = ((-1 : ℂ) ^ ((v * b : Nat) : ℤ)) := by
    rw [show SExpr.evalF primerDefs (F + 1) c'
            ((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b")))
          = (SExpr.evalF primerDefs (F + 1) c' (SExpr.neg (SExpr.lit 1)))
            ^ toI (SExpr.evalF primerDefs (F + 1) c' ((SExpr.var "v").mul (SExpr.var "b")))
        from by conv_lhs => rw [SExpr.evalF],
        hneg1, valN_mul primerDefs (F + 1) c' _ _ v b (hvv _) (hbv _),
        show ∀ m : Nat, toI ((m : ℂ)) = (m : ℤ) from by intro m; simp [toI]]
  have hsq : SExpr.evalF primerDefs (F + 1) c' (SExpr.sqrt (SExpr.lit 2))
      = (Real.sqrt 2 : ℂ) := by
    rw [show SExpr.evalF primerDefs (F + 1) c' (SExpr.sqrt (SExpr.lit 2))
          = ((Real.sqrt (SExpr.evalF primerDefs (F + 1) c' (SExpr.lit 2)).re : ℝ) : ℂ)
        from by conv_lhs => rw [SExpr.evalF], valN_lit]
    norm_num
  have hsub : SExpr.evalF primerDefs (F + 1) c'
        ((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2)))
      = 1 - ((N % 2 : Nat) : ℂ) := by
    rw [show SExpr.evalF primerDefs (F + 1) c'
            ((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2)))
          = SExpr.evalF primerDefs (F + 1) c' (SExpr.lit 1)
            - SExpr.evalF primerDefs (F + 1) c' ((SExpr.var "n").mod (SExpr.lit 2))
        from by conv_lhs => rw [SExpr.evalF], valN_lit, hmod]
    norm_num
  have hdiv : SExpr.evalF primerDefs (F + 1) c'
        (((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
          (SExpr.sqrt (SExpr.lit 2)))
      = ((-1 : ℂ) ^ ((v * b : Nat) : ℤ)) / (Real.sqrt 2 : ℂ) := by
    rw [show SExpr.evalF primerDefs (F + 1) c'
            (((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
              (SExpr.sqrt (SExpr.lit 2)))
          = SExpr.evalF primerDefs (F + 1) c'
              ((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b")))
            / SExpr.evalF primerDefs (F + 1) c' (SExpr.sqrt (SExpr.lit 2))
        from by conv_lhs => rw [SExpr.evalF], hexp, hsq]
  rw [show SExpr.evalF primerDefs (F + 1) c' hIterBody
        = SExpr.evalF primerDefs (F + 1) c'
            (((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2))).mul
              (SExpr.app "delta" [.var "b", .var "v"]))
          + SExpr.evalF primerDefs (F + 1) c'
            (((SExpr.var "n").mod (SExpr.lit 2)).mul
              (((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
                (SExpr.sqrt (SExpr.lit 2))))
      from by conv_lhs => rw [SExpr.evalF]]
  rw [show SExpr.evalF primerDefs (F + 1) c'
          (((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2))).mul
            (SExpr.app "delta" [.var "b", .var "v"]))
        = SExpr.evalF primerDefs (F + 1) c'
            ((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2)))
          * SExpr.evalF primerDefs (F + 1) c' (SExpr.app "delta" [.var "b", .var "v"])
      from by conv_lhs => rw [SExpr.evalF],
      show SExpr.evalF primerDefs (F + 1) c'
          (((SExpr.var "n").mod (SExpr.lit 2)).mul
            (((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
              (SExpr.sqrt (SExpr.lit 2))))
        = SExpr.evalF primerDefs (F + 1) c' ((SExpr.var "n").mod (SExpr.lit 2))
          * SExpr.evalF primerDefs (F + 1) c'
            ((((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
              (SExpr.sqrt (SExpr.lit 2))))
      from by conv_lhs => rw [SExpr.evalF],
      hsub, hdel, hmod, hdiv]


/-- the literal-argument instance. -/
theorem hIter_value (F : Nat) (c : Ctx) (N v b : Nat) :
    SExpr.evalF primerDefs (F + 2) c (SExpr.app "hIter" [.lit N, .lit v, .lit b])
      = (1 - ((N % 2 : Nat) : ℂ)) * (if b = v then (1 : ℂ) else 0)
        + ((N % 2 : Nat) : ℂ)
          * (((-1 : ℂ) ^ ((v * b : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)) :=
  hIter_value_gen F c _ _ _ N v b (valN_lit _ _ _ _) (valN_lit _ _ _ _) (valN_lit _ _ _ _)

/-! ### §12c ★★★★★★ `hLayerCollapsed` MEETS ITS SPEC -/

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ★★★★★★ **`n` `H`s ON ONE WIRE MEET THE CORPUS SPEC**, ∀ `dim`, ∀ `n`, ∀ `v < 2`.

The whole content is `H² = I`: Rail §14e `c_eval_hRepeat` gives the channel as `I` at even `n` and
`H` at odd `n`, and §12b's `hIter_value` says the parsed coefficients are exactly that case split.
The row matches them.

⚠ Not a Σ like `nparH`'s: this one carries a RELATIVE phase, `(-1)^(v*b)/√2`, which the density
does see. `v < 2` is what makes `(-1)^v` and `Nat.testBit v 0` agree — the binder earns its keep
here exactly as it did in `kickbackCX`. -/
theorem hLayer_correct (F : Nat) (c : Ctx) (dim B N : Nat) (hB : B < dim)
    -- ⚠ FUEL-GENERAL, all three: the Σ re-reads them one level down.  A var lookup consumes no
    -- fuel, so this costs nothing to state and a fuel-specific version simply would not reach.
    (hBv : ∀ (G : Nat) (z : ℂ), SExpr.evalF primerDefs G (c.withVar "v" z) (SExpr.var "base")
            = ((B : Nat) : ℂ))
    (hBv' : ∀ (G : Nat) (z w : ℂ),
      SExpr.evalF primerDefs G ((c.withVar "v" z).withVar "b" w) (SExpr.var "base")
        = ((B : Nat) : ℂ))
    (hNv : ∀ (G : Nat) (z w : ℂ),
      SExpr.evalF primerDefs G ((c.withVar "v" z).withVar "b" w) (SExpr.var "n")
        = ((N : Nat) : ℂ))
    (hbnd : ∀ z : ℂ, toN (SExpr.evalF primerDefs (F + 2) (c.withVar "v" z) (SExpr.lit 2)) = 2) :
    specTriple hLayerReq primerDefs (F + 2) c dim
      ((List.range N).foldl
        (fun acc _ => Com.useq acc (Com.embedU (BaseUCom.H B))) Com.cskip) := by
  refine CorpusRail.specTriple_of_conjugation hLayerReq primerDefs (F + 2) c dim _
    (if N % 2 = 0 then 1 else uc_eval (BaseUCom.H B : BaseUCom dim))
    (CorpusRail.c_eval_hRepeat dim B hB N) _ _ hLayer_assumes hLayer_ensures rfl ?_
  rw [hLayer_binders]
  intro jv hjv
  rw [show toN (SExpr.evalF primerDefs (F + 2) c (SExpr.lit 2)) = 2 from by
        simp [SExpr.evalF, toN, toI]] at hjv
  set cc : Ctx := c.withVar "v" ((jv : Nat) : ℂ) with hcc
  -- the ASSUMES basis state
  have hpre : Ket.toVec primerDefs (F + 2) cc dim
        (.w (.ketE (.var "v") (.one .q (.var "base"))))
      = f_to_vec dim (setAt (fun _ => false) B (Nat.testBit jv 0)) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    have hw : Band.wires primerDefs (F + 2) cc (Band.one Space.q (SExpr.var "base")) = [B] := by
      simp [Band.wires, hcc, valN_toN (hBv _ _)]
    have hv : toN (SExpr.evalF primerDefs (F + 2) cc (SExpr.var "v")) = jv := by
      refine valN_toN ?_
      refine valN_var _ _ _ _ _ ?_
      rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    simp [basisOf, writeBits, hw, hv, List.zipIdx]
  -- each Σ branch: the parsed coefficient times the basis ket it names
  have hbr : ∀ j : Nat,
      Ket.toVec primerDefs (F + 2) (cc.withVar "b" ((j : Nat) : ℂ)) dim
        (.smul (.app "hIter" [.var "n", .var "v", .var "b"])
          (.w (.ketE (.var "b") (.one .q (.var "base")))))
      = ((1 - ((N % 2 : Nat) : ℂ)) * (if j = jv then (1 : ℂ) else 0)
          + ((N % 2 : Nat) : ℂ) * (((-1 : ℂ) ^ ((jv * j : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)))
        • f_to_vec dim (setAt (fun _ => false) B (Nat.testBit j 0)) := by
    intro j
    have hvj : ∀ G, SExpr.evalF primerDefs G (cc.withVar "b" ((j : Nat) : ℂ)) (SExpr.var "v")
        = ((jv : Nat) : ℂ) := by
      intro G; refine valN_var _ _ _ _ _ ?_; rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    have hbj : ∀ G, SExpr.evalF primerDefs G (cc.withVar "b" ((j : Nat) : ℂ)) (SExpr.var "b")
        = ((j : Nat) : ℂ) := by
      intro G; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
    rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl,
        hIter_value_gen F _ _ _ _ N jv j (by rw [hcc]; exact hNv _ _ _) (hvj _) (hbj _)]
    congr 2
    have hw : Band.wires primerDefs (F + 2) (cc.withVar "b" ((j : Nat) : ℂ))
        (Band.one Space.q (SExpr.var "base")) = [B] := by
      simp [Band.wires, hcc, valN_toN (hBv' _ _ _)]
    simp [basisOf, writeBits, hw, valN_toN (hbj _), List.zipIdx]
  have hpost : Ket.toVec primerDefs (F + 2) cc dim
        (Ket.sum "b" (.lit 2)
          (.smul (.app "hIter" [.var "n", .var "v", .var "b"])
            (.w (.ketE (.var "b") (.one .q (.var "base"))))))
      = ((1 - ((N % 2 : Nat) : ℂ)) * (if 0 = jv then (1 : ℂ) else 0)
          + ((N % 2 : Nat) : ℂ) * (((-1 : ℂ) ^ ((jv * 0 : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)))
        • f_to_vec dim (setAt (fun _ => false) B (Nat.testBit 0 0))
        + (((1 - ((N % 2 : Nat) : ℂ)) * (if 1 = jv then (1 : ℂ) else 0)
          + ((N % 2 : Nat) : ℂ) * (((-1 : ℂ) ^ ((jv * 1 : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)))
        • f_to_vec dim (setAt (fun _ => false) B (Nat.testBit 1 0)) + 0) := by
    rw [toVec_sum, show toN (SExpr.evalF primerDefs (F + 2) cc (SExpr.lit 2)) = 2 from by
          simp [SExpr.evalF, toN, toI]]
    -- ⚠ `toVec_sum`'s `(j : ℂ)` coerces the LIST; `map_flatMap_singleton` turns it back into a
    -- map over ℕ, and it must go through `simp` (the `do`-notation form is not syntactically a
    -- `flatMap`).  Same trap as Rail §14d's.
    rw [show List.range 2 = [0, 1] from rfl]
    have h0 := hbr 0
    have h1 := hbr 1
    norm_num at h0 h1
    simp [CorpusRail.map_flatMap_singleton, h0, h1]
  -- ★ the `|0⟩`/`|1⟩` cells the two branches name
  have hset : ∀ w : Bool, setAt (fun _ => false) B w
      = FormalRV.Framework.update (setAt (fun _ => false) B (Nat.testBit jv 0)) B w := by
    intro w; funext k
    simp only [setAt, FormalRV.Framework.update]
    by_cases hk : k = B <;> simp [hk]
  -- ⚠ the residual `underBinders … []` again — `show` strips it, `rw` cannot.
  show (if N % 2 = 0 then 1 else uc_eval (BaseUCom.H B : BaseUCom dim))
        * Ket.toVec primerDefs (F + 2) cc dim
            (.w (.ketE (.var "v") (.one .q (.var "base"))))
      = Ket.toVec primerDefs (F + 2) cc dim
          (Ket.sum "b" (.lit 2)
            (.smul (.app "hIter" [.var "n", .var "v", .var "b"])
              (.w (.ketE (.var "b") (.one .q (.var "base"))))))
  rw [hpre, hpost]
  by_cases hpar : N % 2 = 0
  · rw [if_pos hpar, hpar, Matrix.one_mul]
    interval_cases jv <;> norm_num
  · have hpar1 : N % 2 = 1 := by omega
    rw [if_neg hpar, hpar1,
        FormalRV.Framework.f_to_vec_H_uc_eval dim B hB
          (setAt (fun _ => false) B (Nat.testBit jv 0))]
    rw [← hset false, ← hset true,
        show setAt (fun _ => false) B (Nat.testBit jv 0) B = Nat.testBit jv 0 from by
          simp [setAt]]
    interval_cases jv <;>
      simp [FormalRV.QParam.Ex1.sqrt2_half_eq_inv, neg_smul] <;> module


open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  All five hypotheses are inhabited at `base = 0`, `n = 1`,
    `dim = 1`.  ⚠ `n = 1`, not `0`: at `n = 0` the channel is the empty fold and the row would hold
    for the trivial reason, exercising neither `H` nor the odd branch of `hIter`. -/
theorem hLayer_row_is_satisfiable (F : Nat) :
    specTriple hLayerReq primerDefs (F + 2)
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      ((List.range 1).foldl
        (fun acc _ => Com.useq acc (Com.embedU (BaseUCom.H 0))) Com.cskip) := by
  refine hLayer_correct F _ 1 0 1 (by omega) ?_ ?_ ?_ ?_
  · intro G z; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro G z w; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro G z w; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z; simp [SExpr.evalF, toN, toI]

/-! ## §13 ★★★★★★ `rzLadder` — a RELATIVE phase on a SUPERPOSITION input

⚠⚠ **THE `assumes` IS A SUPERPOSITION ON PURPOSE, AND THAT IS WHAT GIVES THE ROW CONTENT.**
`ExB_HPhase.lean`'s defect list records it as **D6**: on a BASIS input an `Rz` ladder's phase is
global, the density does not see it, and a verification stated that way is content-free.  (That is
`CorpusRail.toVec_outer_phase_blind`, found independently on this rail.)  `|0⟩ + |1⟩` is exactly
the case where the phase survives, and `ExB.rzChainU_relative_phase` is the theorem for it.

★★ THE ANGLE CONVENTION, CHECKED RATHER THAN ASSUMED.  `Circ.Rz q k` lowers to
`BaseUCom.Rz (-(π / 2^k)) q` (`GateLangLower.lean:77-79`), so `n` copies accumulate `-nπ/2^j`;
and the spec's `ω(-n, 2^(j+1))` is `exp(2πi·(-n)/2^(j+1)) = exp(-iπn/2^j)`.  They agree — but the
SIGN is the part that had to be looked up, not guessed. -/

qparmspec_def rzLadderReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "rzLadder"

theorem rzLadder_binders : rzLadderReq.binders = [] := rfl

theorem rzLadder_body :
    (primerGadgets.find? (fun d => d.name == "rzLadder")).map GadgetDef.body
      = some (Circ.forRange "i" (.lit 0) (.var "n") (Circ.Rz (.var "q0") (.var "j"))) := rfl

theorem rzLadder_assumes : rzLadderReq.assumes
    = some { ket := (Ket.add
        (.w (.ketConst false (.one .q (.var "q0"))))
        (.w (.ketConst true (.one .q (.var "q0"))))) } := rfl

theorem rzLadder_ensures : rzLadderReq.ensures
    = some { ket := (Ket.add
        (.w (.ketConst false (.one .q (.var "q0"))))
        (.smul (.omega (.neg (.var "n")) ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1))))
          (.w (.ketConst true (.one .q (.var "q0")))))) } := rfl

/-- ★★★ **THE CORPUS'S `rzLadder` IS `ExB.rzLadder`** — the same term, by `rfl`. -/
theorem rzLadder_body_is_ExB :
    (primerGadgets.find? (fun d => d.name == "rzLadder")).map GadgetDef.body
      = some (FormalRV.QParam.ExB.rzLadder "q0" "n" "i" (.var "j")) := rfl

/-- ★★★★★ …and it lowers to the shipped phase chain, at a CONSTANT angle: the index expression is
    `j`, which the loop binder `i` does not touch. -/
theorem rzLadder_lower (dim : Nat) (env : VarEnv) (f Q N J : Nat)
    (hq : (GExpr.var "q0").eval env [] = Q) (hn : (GExpr.var "n").eval env [] = N)
    (hj : (GExpr.var "j").eval env [] = J) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt primerGadgets [] (f + 2) env
          (FormalRV.QParam.ExB.rzLadder "q0" "n" "i" (.var "j"))) env 0
      = some (FormalRV.QParam.ExB.rzChainCom dim Q
          (fun _ => -(Real.pi / (2 : ℝ) ^ J)) N) := by
  have hth : (fun k : Nat => -(Real.pi / (2 : ℝ) ^ ((GExpr.var "j").eval (("i", k) :: env) [])))
      = (fun _ : Nat => -(Real.pi / (2 : ℝ) ^ J)) := by
    funext k
    rw [FormalRV.QParam.Ex1.eval_var_cons_ne (by decide : ("i" == "j") = false) k env [], hj]
  rw [FormalRV.QParam.ExB.rzLadder_lowers primerGadgets [] f dim env "q0" "n" "i" (.var "j")
        (by decide) Q N hq hn, hth]

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ★★★★★★ **`rzLadder` MEETS ITS SPEC**, ∀ `dim`, ∀ `n`, ∀ `q0 < dim`, ∀ rotation index `j`.

`n` `Rz`s on one wire multiply the `|1⟩` branch by `exp(i·Σθ)` and leave `|0⟩` alone — that is
`ExB.rzChainU_relative_phase`, and this row is the join of it to the parse.

★★ THE ANGLE CONVENTION IS THE WHOLE ARITHMETIC CONTENT.  `Circ.Rz q j` lowers to angle
`-(π/2^j)`, so `n` copies give `-nπ/2^j`; the spec's `ω(-n, 2^(j+1))` is
`exp(2πi·(-n)/2^(j+1)) = exp(-iπn/2^j)`.  Equal — checked against `GateLangLower.lean:77`, not
assumed.

⚠ The `assumes` is a SUPERPOSITION, which is what gives the row content: on a basis input this
ladder's phase would be global and the density would not see it (`ExB`'s defect D6, and
`CorpusRail.toVec_outer_phase_blind`). -/
theorem rzLadder_correct (F : Nat) (c : Ctx) (dim Q N J : Nat) (hQ : Q < dim) (hd : 0 < dim)
    (hq0 : SExpr.evalF primerDefs F c (SExpr.var "q0") = ((Q : Nat) : ℂ))
    (hnn : SExpr.evalF primerDefs F c (SExpr.var "n") = ((N : Nat) : ℂ))
    (hjj : SExpr.evalF primerDefs F c (SExpr.var "j") = ((J : Nat) : ℂ)) :
    specTriple rzLadderReq primerDefs F c dim
      (FormalRV.QParam.ExB.rzChainCom dim Q (fun _ => -(Real.pi / (2 : ℝ) ^ J)) N) := by
  refine CorpusRail.specTriple_of_state_map rzLadderReq primerDefs F c dim hd _ _
    (FormalRV.QParam.ExB.comUnitary_rzChainCom dim Q _ N) _ _
    rzLadder_assumes rzLadder_ensures rfl ?_
  rw [rzLadder_binders]
  have hw : Band.wires primerDefs F c (Band.one Space.q (SExpr.var "q0")) = [Q] := by
    simp [Band.wires, valN_toN hq0]
  have hz : basisOf primerDefs F c (Writer.ketConst false (.one .q (SExpr.var "q0")))
      (fun _ => false) = FormalRV.Framework.update (fun _ => false) Q false := by
    simp only [basisOf, hw]
    rw [CorpusRail.foldl_setAt_false _ _ (fun _ => rfl)]
    funext k; simp [FormalRV.Framework.update]
  have ho : basisOf primerDefs F c (Writer.ketConst true (.one .q (SExpr.var "q0")))
      (fun _ => false) = FormalRV.Framework.update (fun _ => false) Q true := by
    simp only [basisOf, hw, List.foldl_cons, List.foldl_nil]
    exact CorpusRail.setAt_eq_update _ _ _
  show uc_eval _ * Ket.toVec primerDefs F c dim _ = Ket.toVec primerDefs F c dim _
  rw [CorpusRail.toVec_add, CorpusRail.toVec_add,
      toVec_of_isBasis _ _ _ _ _ rfl, toVec_of_isBasis _ _ _ _ _ rfl,
      CorpusRail.toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, hz, ho,
      FormalRV.QParam.ExB.rzChainU_relative_phase dim Q hQ hd _ (fun _ => false) N]
  congr 1
  -- ★ the two phases: `exp(i · Σ_{k<n} -(π/2^j))` and the parsed `ω(-n, 2^(j+1))`
  have hsum : (∑ _k ∈ Finset.range N, -(Real.pi / (2 : ℝ) ^ J))
      = -((N : ℝ) * (Real.pi / (2 : ℝ) ^ J)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsum]
  have h2 : ((2 : ℂ)) ^ ((J : Nat) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have homega : SExpr.evalF primerDefs F c
        (SExpr.omega (SExpr.neg (SExpr.var "n"))
          ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1))))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(N : ℂ)) / ((2 : ℂ) ^ ((J : Nat) + 1))) := by
    rw [show SExpr.evalF primerDefs F c
            (SExpr.omega (SExpr.neg (SExpr.var "n"))
              ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1))))
          = (let kk := SExpr.evalF primerDefs F c (SExpr.neg (SExpr.var "n"))
             let nn := SExpr.evalF primerDefs F c
               ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1)))
             if nn = 0 then 1 else Complex.exp (2 * (Real.pi : ℂ) * Complex.I * kk / nn))
        from by conv_lhs => rw [SExpr.evalF]]
    have hneg : SExpr.evalF primerDefs F c (SExpr.neg (SExpr.var "n")) = -((N : Nat) : ℂ) := by
      rw [show SExpr.evalF primerDefs F c (SExpr.neg (SExpr.var "n"))
            = -(SExpr.evalF primerDefs F c (SExpr.var "n")) from by conv_lhs => rw [SExpr.evalF],
          hnn]
    have hpow : SExpr.evalF primerDefs F c
          ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1)))
        = ((2 : ℂ)) ^ ((J : Nat) + 1) := by
      rw [show SExpr.evalF primerDefs F c ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1)))
            = (SExpr.evalF primerDefs F c (SExpr.lit 2))
              ^ toI (SExpr.evalF primerDefs F c ((SExpr.var "j").add (SExpr.lit 1)))
          from by conv_lhs => rw [SExpr.evalF], valN_lit,
          valN_add primerDefs F c _ _ J 1 hjj (valN_lit _ _ _ _),
          show ∀ m : Nat, toI ((m : ℂ)) = (m : ℤ) from by intro m; simp [toI]]
      rw [zpow_natCast]
      norm_num
    simp only [hneg, hpow, if_neg h2]
  rw [homega]
  congr 1
  have hp : ((2 : ℂ)) ^ ((J : Nat)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_succ]
  push_cast
  field_simp

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at `q0 = 0`, `n = 1`, `j = 0`, `dim = 1`.

⚠ `n = 1` and `j = 0`, not `n = 0`: at `n = 0` the chain is `cskip` and the row holds for the
trivial reason.  At `j = 0` the angle is `-π` — the gate is `Z` — and `ω(-1, 2) = exp(-iπ) = -1`,
so the instance really says `|0⟩ + |1⟩ ↦ |0⟩ − |1⟩`.  That is the phase SURVIVING, which is the
whole point of stating this row on a superposition. -/
theorem rzLadder_row_is_satisfiable (F : Nat) :
    specTriple rzLadderReq primerDefs F
      { vars := [("q0", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ)), ("j", ((0 : Nat) : ℂ))] } 1
      (FormalRV.QParam.ExB.rzChainCom 1 0 (fun _ => -(Real.pi / (2 : ℝ) ^ 0)) 1) := by
  refine rzLadder_correct F _ 1 0 1 0 (by omega) (by omega) ?_ ?_ ?_ <;>
    (refine valN_var _ _ _ _ _ ?_; simp [Ctx.lookupVar])

/-! ## §14 ★★★★★★ `rungCell` — a CONTROLLED phase, and a GLOBAL one

★ Both `assumes` and `ensures` name the SAME basis state, differing by a scalar, so this is §14's
`specTriple_of_phase_eigen` shape exactly — the `embedU` arm, which needs no `0 < dim`.

★★ `Circ.ctrl q (.Rz t k)` HAS ITS OWN LOWERING ARM (`GateLangLower.lean:133`), ahead of the
general `.ctrl` arm, and the emitted term is DEFINITIONALLY `BaseUCom.controlled_Rz` — so
`QPE.controlled_Rz_acts_on_basis_correct` is the eigenvector fact, already proved. -/

qparmspec_def rungCellReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "rungCell"

theorem rungCell_binders :
    rungCellReq.binders = [("u", some (.lit 2)), ("v", some (.lit 2))] := rfl

theorem rungCell_body :
    (primerGadgets.find? (fun d => d.name == "rungCell")).map GadgetDef.body
      = some (Circ.ctrl (((GExpr.var "base").add (.lit 1)).add (.var "k"))
                (Circ.Rz (.var "base") ((GExpr.var "k").add (.lit 1)))) := rfl

theorem rungCell_assumes : rungCellReq.assumes
    = some { ket := .w (.tensor
        (.ketE (.var "u") (.one .q (((SExpr.var "base").add (.lit 1)).add (.var "k"))))
        (.ketE (.var "v") (.one .q (.var "base")))) } := rfl

theorem rungCell_ensures : rungCellReq.ensures
    = some { ket := (Ket.smul
        (.omega (.neg ((SExpr.var "u").mul (SExpr.var "v")))
          ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2))))
        (.w (.tensor
          (.ketE (.var "u") (.one .q (((SExpr.var "base").add (.lit 1)).add (.var "k"))))
          (.ketE (.var "v") (.one .q (.var "base")))))) } := rfl

/-- ★★★★★ **…AND IT LOWERS TO `controlled_Rz`** — the dedicated arm's emitted term IS that
    constant, so this is `rfl` once the `0 +` offsets are normalised. -/
theorem rungCell_lower (dim : Nat) (env : VarEnv) (B K : Nat)
    (hb : (GExpr.var "base").eval env [] = B) (hk : (GExpr.var "k").eval env [] = K) :
    (Circ.ctrl (((GExpr.var "base").add (.lit 1)).add (.var "k"))
        (Circ.Rz (.var "base") ((GExpr.var "k").add (.lit 1)))).toBaseCom [] dim env 0
      = some (Com.embedU (FormalRV.SQIRPort.controlled_Rz (B + 1 + K) B
          (-(Real.pi / (2 : ℝ) ^ (K + 1))))) := by
  have he1 : ((((GExpr.var "base").add (.lit 1)).add (.var "k")).eval env []) = B + 1 + K := by
    show (GExpr.var "base").eval env [] + (GExpr.lit 1).eval env []
        + (GExpr.var "k").eval env [] = _
    rw [hb, hk]; rfl
  have he2 : (((GExpr.var "k").add (.lit 1)).eval env []) = K + 1 := by
    show (GExpr.var "k").eval env [] + (GExpr.lit 1).eval env [] = _
    rw [hk]; rfl
  conv_lhs => rw [Circ.toBaseCom]
  rw [he1, he2, hb]
  simp only [Nat.zero_add]
  rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ★★★★★★ **`rungCell` MEETS ITS SPEC**, ∀ `dim`, ∀ `base`, ∀ `k`, ∀ `u v < 2`.

A controlled `Rz` is DIAGONAL: it multiplies the basis state by `exp(iλ)` exactly when both wires
carry `1`, and by `1` otherwise.  That is `SQIRPort.controlled_Rz_acts_on_basis_correct`, and the
row is the join of it to the parse.

★★ THE ANGLE AGAIN, CHECKED: `Circ.Rz t (k+1)` contributes `λ = -(π/2^(k+1))`, and the spec's
`ω(-(u·v), 2^(k+2))` is `exp(-2πi·uv/2^(k+2)) = exp(-iπ·uv/2^(k+1))`.  At `u = v = 1` that is
`exp(iλ)`; otherwise `uv = 0` and both sides are `1`.

⚠ THIS IS A GLOBAL PHASE, so `specTriple` cannot see it
(`CorpusRail.toVec_outer_phase_blind`) — which is why the driver takes the EIGENVECTOR equation
and this row really does pin the parsed scalar. -/
theorem rungCell_correct (F : Nat) (c : Ctx) (dim B K : Nat) (hlt : B + 1 + K < dim)
    (hb : ∀ (z w : ℂ), SExpr.evalF primerDefs F ((c.withVar "u" z).withVar "v" w)
            (SExpr.var "base") = ((B : Nat) : ℂ))
    (hk : ∀ (z w : ℂ), SExpr.evalF primerDefs F ((c.withVar "u" z).withVar "v" w)
            (SExpr.var "k") = ((K : Nat) : ℂ)) :
    specTriple rungCellReq primerDefs F c dim
      (Com.embedU (FormalRV.SQIRPort.controlled_Rz (B + 1 + K) B
        (-(Real.pi / (2 : ℝ) ^ (K + 1))))) := by
  refine CorpusRail.specTriple_of_phase_eigen rungCellReq primerDefs F c dim _ _ _
    rungCell_assumes rungCell_ensures ?_
  rw [rungCell_binders]
  intro ju hju
  rw [show toN (SExpr.evalF primerDefs F c (SExpr.lit 2)) = 2 from by
        simp [SExpr.evalF, toN, toI]] at hju
  intro jv hjv
  rw [show toN (SExpr.evalF primerDefs F (c.withVar "u" ((ju : Nat) : ℂ)) (SExpr.lit 2)) = 2 from by
        simp [SExpr.evalF, toN, toI]] at hjv
  set cc : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hne : B + 1 + K ≠ B := by omega
  have hqn : toN (SExpr.evalF primerDefs F cc
      ((((SExpr.var "base").add (.lit 1)).add (.var "k")))) = B + 1 + K :=
    valN_toN (valN_add primerDefs F cc _ _ (B + 1) K
      (valN_add primerDefs F cc _ _ B 1 (hb _ _) (valN_lit _ _ _ _)) (hk _ _))
  have hbn : toN (SExpr.evalF primerDefs F cc (SExpr.var "base")) = B := valN_toN (hb _ _)
  have hcq : Band.wires primerDefs F cc
      (Band.one Space.q (((SExpr.var "base").add (.lit 1)).add (.var "k"))) = [B + 1 + K] := by
    simp [Band.wires, hqn]
  have hct : Band.wires primerDefs F cc (Band.one Space.q (SExpr.var "base")) = [B] := by
    simp [Band.wires, hbn]
  have hu : toN (SExpr.evalF primerDefs F cc (SExpr.var "u")) = ju := by
    refine valN_toN ?_; refine valN_var _ _ _ _ _ ?_
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hv : toN (SExpr.evalF primerDefs F cc (SExpr.var "v")) = jv := by
    refine valN_toN ?_; refine valN_var _ _ _ _ _ ?_
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  set g : BasisFn := basisOf primerDefs F cc
      (Writer.tensor
        (.ketE (.var "u") (.one .q (((SExpr.var "base").add (.lit 1)).add (.var "k"))))
        (.ketE (.var "v") (.one .q (SExpr.var "base")))) (fun _ => false) with hg
  have hgq : g (B + 1 + K) = Nat.testBit ju 0 := by
    simp [hg, basisOf, writeBits, hcq, hct, hu, hv, List.zipIdx, setAt, hne]
  have hgt : g B = Nat.testBit jv 0 := by
    simp [hg, basisOf, writeBits, hcq, hct, hu, hv, List.zipIdx, setAt]
  show uc_eval _ * Ket.toVec primerDefs F cc dim _ = _ • Ket.toVec primerDefs F cc dim _
  rw [toVec_of_isBasis _ _ _ _ _ rfl, ← hg,
      FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim (B + 1 + K) B
        (by omega) (by omega) (by omega) _ g, hgq, hgt]
  congr 1
  -- the parsed `ω` IS that eigenvalue
  have h2 : ((2 : ℂ)) ^ ((K : Nat) + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have homega : SExpr.evalF primerDefs F cc
        (SExpr.omega (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v")))
          ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2))))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((ju * jv : Nat) : ℂ))
          / ((2 : ℂ) ^ ((K : Nat) + 2))) := by
    rw [show SExpr.evalF primerDefs F cc
            (SExpr.omega (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v")))
              ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2))))
          = (let kk := SExpr.evalF primerDefs F cc (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v")))
             let nn := SExpr.evalF primerDefs F cc
               ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2)))
             if nn = 0 then 1 else Complex.exp (2 * (Real.pi : ℂ) * Complex.I * kk / nn))
        from by conv_lhs => rw [SExpr.evalF]]
    have hneg : SExpr.evalF primerDefs F cc
          (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v"))) = -((ju * jv : Nat) : ℂ) := by
      rw [show SExpr.evalF primerDefs F cc (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v")))
            = -(SExpr.evalF primerDefs F cc ((SExpr.var "u").mul (SExpr.var "v")))
          from by conv_lhs => rw [SExpr.evalF],
          valN_mul primerDefs F cc _ _ ju jv
            (valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]))
            (valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]))]
    have hpow : SExpr.evalF primerDefs F cc
          ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2)))
        = ((2 : ℂ)) ^ ((K : Nat) + 2) := by
      rw [show SExpr.evalF primerDefs F cc ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2)))
            = (SExpr.evalF primerDefs F cc (SExpr.lit 2))
              ^ toI (SExpr.evalF primerDefs F cc ((SExpr.var "k").add (SExpr.lit 2)))
          from by conv_lhs => rw [SExpr.evalF], valN_lit,
          valN_add primerDefs F cc _ _ K 2 (hk _ _) (valN_lit _ _ _ _),
          show ∀ m : Nat, toI ((m : ℂ)) = (m : ℤ) from by intro m; simp [toI]]
      rw [zpow_natCast]
      norm_num
    simp only [hneg, hpow, if_neg h2]
  rw [homega]
  have hp : ((2 : ℂ)) ^ ((K : Nat) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  interval_cases ju <;> interval_cases jv <;>
    simp only [Nat.testBit_zero, Nat.zero_mul, Nat.mul_zero, Nat.mul_one, Nat.one_mul] <;>
    norm_num <;>
    · congr 1
      rw [show ((2 : ℂ)) ^ ((K : Nat) + 2) = (2 : ℂ) ^ (K : Nat) * 4 from by ring,
          show ((2 : ℂ)) ^ ((K : Nat) + 1) = (2 : ℂ) ^ (K : Nat) * 2 from by ring]
      have hk0 : ((2 : ℂ)) ^ ((K : Nat)) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      field_simp
      ring

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at `base = 0`, `k = 0`, `dim = 2`.

⚠ At `k = 0` the angle is `-π/2` — the gate is a controlled-`S` — and `ω(-1, 4) = exp(-iπ/2) = -i`,
so the `u = v = 1` branch really multiplies by `-i`.  A witness at a `k` where the phase collapsed
to `1` would exercise nothing. -/
theorem rungCell_row_is_satisfiable (F : Nat) :
    specTriple rungCellReq primerDefs F
      { vars := [("base", ((0 : Nat) : ℂ)), ("k", ((0 : Nat) : ℂ))] } 2
      (Com.embedU (FormalRV.SQIRPort.controlled_Rz (0 + 1 + 0) 0
        (-(Real.pi / (2 : ℝ) ^ (0 + 1))))) := by
  refine rungCell_correct F _ 2 0 0 (by omega) ?_ ?_ <;>
    (intro z w; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])

/-! ## §15 ★★★★★★ `mz` — THE CORPUS'S FIRST **RELEASE** ROW, AND ITS FIRST MEASURING ONE

Every row above this one is a UNITARY conjugation.  `mz` measures, and the point of the gadget is
that the measured wire comes back to `|0⟩` *whatever amplitudes it carried* — which is why the
`ensures` is proved below without ever evaluating `cos(theta)`, `sin(theta)` or
`ω(phaseNum, phaseDen)`.  The release calculus already had this; the row is the weld.

★★ **`gadget mz`'s BODY *IS* `Circ.mzInto`.**  `measure q0 ↦ c[cb]` + `when c[cb]: X(q0)` parses to
`Circ.measure (.var "q0") (.var "cb") ⨾ Circ.cif (.var "cb") (.X (.var "q0"))` (`#eval`'d, not
guessed), which is `Circ.mzInto` unfolded, and `zeroAt_mzInto_cell` is stated at exactly that pair
of `Com.meas`es.  So the whole mathematical content is borrowed and the row is the
`satisfiesWriter` bookkeeping around it.

★★★ **THE RECORD BASE `cb` IS A GADGET PARAMETER (2026-08-24), AND THAT CHANGED WHAT THIS ROW
NEEDS.**  The block used to declare `[q: q0 + 1, c: 1](q0)` and write a bare `c[0]`.  Under the
owner's convention — classical bits are 0-based PER UNIT, consecutive, and NEVER REUSED — a bare
`c[0]` is reuse by construction: every instantiation targets slot `0`, so two uses in one program
collide, and no `requires` conjunct can rescue an unplaceable slot.  The header is now
`[q: q0 + 1, c: cb + 1](q0, cb)`, matching `gadgetPaper` (`e52e4aba`) and the ten corpus gadgets
that already took a base.  ★ The PROOF BODY below is unchanged apart from `0 ↦ CB`: it never
evaluates an amplitude, so nothing about the superposition had to move.

⚠⚠ **THIS ROW PROVES THE `ensures` AND *NOT* THE `outcomes`.**  ONE of the two reasons recorded on
2026-08-23 survives, and it is a READER defect rather than a defective spec:

  **The spec reader adds a base the circuit half already removed.**  `parseSlot` builds `c[cb]` as
  `#rec + cb`; `parseFile` substitutes the declared `q:` width for a PROGRAM but `dropRecBase`
  DELETES it for a GADGET (`Parser.lean:956`/`:1701`), so the body's slot is the bare wire `cb` —
  which is what the `#eval` above shows.  The spec half has no counterpart: `ctxOf` sets
  `rbase :=` the declared width for EVERY block, and `mzReq.qWidth` is still `some (q0 + 1)`.  So
  `Pr[ c[cb] = … ]` reads wire `q0 + 1 + cb`, which this circuit never touches.  ⚠ That is a READER
  defect — `c[cb]` is exactly what `00_GRAMMAR.md` §9.6 prescribes for a gadget — so "fix the spec,
  never widen the language" does NOT apply to it.  It is §0′(A) of the handoff and is still open.

★ **THE SECOND REASON IS GONE — IT IS WHAT THE `cb` EDIT BOUGHT.**  The old `requires` said only
`q0 < dim ∧ 0 < phaseDen`, so `q0 = 0` was admitted; there the slot WAS the measured qubit, the
lowering was `Com.meas 0 (X 0) cskip ⨾ Com.meas 0 (X 0) cskip` (measure-and-RESET), the `cif` never
fired, and `Pr[c[0]=1] = 0 ≠ sin²θ`.  `requires` now carries `cb + 1 ≤ dim ∧ q0 + 1 ≤ cb`, which
separates the record slot from the measured wire for EVERY instantiation, not just for the one the
witness samples.

★ Neither reason touches the `ensures`: it names `Space.q` only, so no `recBase` hypothesis appears
below.  ⚠⚠ **AND `hQ0 : Q ≠ 0` IS GONE RATHER THAN REPLACED.**  It existed only because the slot was
pinned to wire `0`, so "measured wire ≠ slot" had to be stated by hand; `q0 + 1 ≤ cb` now *implies*
it.  `hQd : Q < dim` went with it, for the same reason — `Q + 1 ≤ CB` and `CB + 1 ≤ dim` give it —
so the row's two arithmetic hypotheses are literally the two conjuncts the block gained. -/

qparmspec_def mzReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "mz"

theorem mz_binders : mzReq.binders = [] := rfl

/-- ★★★ The `ensures` is a bare WRITER, so `specTriple` takes its `satisfiesWriter` branch. -/
theorem mz_ensures : mzReq.ensures
    = some { ket := .w (.ketConst false (.one .q (.var "q0"))) } := rfl

/-- ★★★ **AND THE `assumes` IS NOT** — a two-term superposition with a root-of-unity phase on the
    `|1⟩` leg.  Pinned because the proof below deliberately never evaluates any of it. -/
theorem mz_assumes : mzReq.assumes
    = some { ket := (Ket.smul (SExpr.cos (SExpr.var "theta"))
                        (.w (.ketConst false (.one .q (.var "q0"))))).add
                    (Ket.smul (SExpr.mul (SExpr.omega (.var "phaseNum") (.var "phaseDen"))
                                (SExpr.sin (.var "theta")))
                        (.w (.ketConst true (.one .q (.var "q0"))))) } := rfl

/-- ★★★ **`mz` LOWERS TO THE TWO `Com.meas`es `zeroAt_mzInto_cell` IS ABOUT.**
    ⚠ Note the asymmetry, which is `toBaseCom`'s and not a typo: the QUBIT index carries `off`, the
    RECORD index does not (`GateLangLower.lean:108`).  It is the arm-for-arm image of `Circ.runAt`
    and is pinned by `EmbedIsAMap`'s `RecordFree`; it holds for programs and gadgets alike.
    ★ Since 2026-08-24 the record index is the caller-supplied `CB`, not the literal `0` — so the
    asymmetry is now visible in the statement instead of being hidden by a coincidence. -/
theorem mz_lower (dim Q CB off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("q0",Q),("cb",CB)]
        (Circ.call "mz" [GExpr.var "q0", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("q0",Q),("cb",CB)] off
      = some (Com.useq (Com.meas (off+Q) (Com.embedU (BaseUCom.X CB)) Com.cskip)
                       (Com.meas CB (Com.embedU (BaseUCom.X (off+Q))) Com.cskip)) := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix in
open FormalRV.QParamSpec.Grover (ZeroAt) in
open FormalRV.QParamSpec.MeasAdderAncilla (zeroAt_mzInto_cell) in
/-- ★★★★★★ **`mz` MEETS ITS `ensures` — THE MEASURED WIRE IS RELEASED TO `|0⟩`**, ∀ `dim`, ∀ `q0`,
and at EVERY amplitude the `assumes` can carry.

★ The three steps, all borrowed: the input is `|0⟩` at the record wire (wire `CB` lies outside the
band `q[q0] = [Q]` because `Q + 1 ≤ CB`, and `Ket.toVec`'s ambient assignment is `fun _ => false`),
`zeroAt_mzInto_cell` runs the release, and `satisfiesWriter_ketConst_of_support` turns the one-sided
support into the writer.  `outer_conjTranspose` discharges the Hermiticity side condition.

⚠ **THE `theta`/`phaseNum`/`phaseDen` PARAMETERS ARE NEVER EVALUATED, ON PURPOSE.**  `hv` pushes the
projector through `toVec_add` and both `toVec_smul`s and lands on the two BASIS legs; the scalars
ride along untouched.  A proof that needed their values would be claiming something the gadget does
not do — and would not survive the `assumes` being reparameterised.

★ **THE TWO ARITHMETIC HYPOTHESES ARE THE BLOCK'S OWN `requires`, CONJUNCT FOR CONJUNCT**:
`hCBd` is `cb + 1 ≤ dim` and `hQCB` is `q0 + 1 ≤ cb`.  The remaining two conjuncts are not needed
and are not assumed — `q0 < dim` FOLLOWS from these two, and `0 < phaseDen` guards an amplitude
this proof never looks at.  ⚠ There is deliberately NO hypothesis about `cb`'s *value* in `c`:
`assumes` and `ensures` name `Space.q` only, so `CB` enters through the `Com` and nowhere else. -/
theorem mz_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim Q CB : Nat)
    (hQ : toN (SExpr.evalF de fuel c (SExpr.var "q0")) = Q)
    (hCBd : CB + 1 ≤ dim) (hQCB : Q + 1 ≤ CB) :
    specTriple mzReq de fuel c dim
      (Com.useq (Com.meas Q (Com.embedU (BaseUCom.X CB)) Com.cskip)
                (Com.meas CB (Com.embedU (BaseUCom.X Q)) Com.cskip)) := by
  set KA : Ket :=
    (Ket.smul (SExpr.cos (SExpr.var "theta"))
        (.w (.ketConst false (.one .q (.var "q0"))))).add
    (Ket.smul (SExpr.mul (SExpr.omega (.var "phaseNum") (.var "phaseDen"))
                (SExpr.sin (.var "theta")))
        (.w (.ketConst true (.one .q (.var "q0"))))) with hKA
  -- ★ THE ONE PLACE THE NEW `requires` CONJUNCT IS SPENT.  It used to be the hypothesis `Q ≠ 0`.
  have hQne : Q ≠ CB := by omega
  have hw : Band.wires de fuel c (Band.one Space.q (SExpr.var "q0")) = [Q] := by
    simp [Band.wires, hQ]
  -- BOTH basis legs read `false` at the record wire `CB`: `ketConst` writes only its own band, and
  -- that band is `[Q]` with `Q ≠ CB`.
  have hb : ∀ bit : Bool,
      basisOf de fuel c (Writer.ketConst bit (Band.one Space.q (SExpr.var "q0")))
        (fun _ => false) CB = false := by
    intro bit
    simp [basisOf, hw, setAt, Ne.symm hQne]
  have hv : BaseUCom.proj CB dim false * Ket.toVec de fuel c dim KA
      = Ket.toVec de fuel c dim KA := by
    rw [hKA, toVec_add, toVec_smul, toVec_smul,
      toVec_of_isBasis _ _ _ _ _ rfl, toVec_of_isBasis _ _ _ _ _ rfl,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      proj_false_on_f_to_vec dim CB (by omega) _,
      proj_false_on_f_to_vec dim CB (by omega) _,
      hb false, hb true]
    simp
  have hz : ZeroAt dim CB (Ket.toVec de fuel c dim KA * (Ket.toVec de fuel c dim KA)ᴴ) := by
    show BaseUCom.proj CB dim false * _ = _
    rw [← Matrix.mul_assoc, hv]
  unfold specTriple
  rw [mz_binders]
  -- ⚠ the residual `underBinders … []` is DEFINITIONALLY the body but `rw` cannot see through it.
  show satisfiesWriter de fuel c dim
      (Writer.ketConst false (Band.one Space.q (SExpr.var "q0")))
      (c_eval _ (Ket.toVec de fuel c dim KA * (Ket.toVec de fuel c dim KA)ᴴ))
  refine satisfiesWriter_ketConst_of_support de fuel c dim _ _ _ _
    (outer_conjTranspose _) ?_
  rw [hw]
  intro q hq
  have hqQ : q = Q := by simpa using hq
  subst hqQ
  exact zeroAt_mzInto_cell dim q CB hQne _ hz

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at `q0 = 1`, `cb = 2`, `dim = 4` — and the lowering is SUPPLIED
    by `mz_lower` rather than assumed, so the row is a theorem about the circuit the file really
    parses to, not about a hand-built `Com`.

    ⚠ **NOT SAMPLED AT A DEGENERATE POINT.**  `q0 = 1` rather than `0`, so the measured wire is not
    the ambient `0`; `cb = 2 ≠ q0`, so the record slot is a genuinely different wire and the `cif`
    can fire; and `dim = 4 > cb + 1`, so the projector is not at the last wire.  ★ Before
    2026-08-24 the second of these had to be argued in prose because the slot was pinned to `0`;
    it is now a conjunct of `requires` and `mz_correct` demands it. -/
theorem mz_row_is_satisfiable (de : DefEnv) (fuel : Nat) :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt primerGadgets [] 8 [("q0",1),("cb",2)]
          (Circ.call "mz" [GExpr.var "q0", GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 4 [("q0",1),("cb",2)] 0 = some C
      ∧ specTriple mzReq de fuel
          { vars := [("q0", ((1 : Nat) : ℂ)), ("cb", ((2 : Nat) : ℂ))] } 4 C := by
  refine ⟨_, mz_lower 4 1 2 0, mz_correct de fuel _ 4 1 2 ?_ (by omega) (by omega)⟩
  rw [valN_var _ _ _ _ (1 : Nat) (by simp [Ctx.lookupVar])]
  simp [toN, toI]


/-! ## §Z  `gadgetPaper` — THE LAST CORPUS BLOCK THAT COULD NOT BE *STATED*.

`specTriple <Req> …` needs a `Req`, and this block had no `qparmspec_def`.  It does now, so the
row is STATABLE.  ⚠ It is not yet PROVABLE: `gp_none_arm` records that its `ensures` is a genuine
superposition (`Σ x < 2^n . α(x) · (…)`), so `Assertion.asWriter` is `none` and `specTriple`
dispatches to the FULL-`dim` density equality — which is false for this block, because it MEASURES
and leaves its record wire in a `[0.5, 0.5]` mixture while the data marginal is exact.
★ A `Writer` cannot express a superposition, so the sound `some w` arm is unreachable for this
block BY CONSTRUCTION and no `.prog` rewrite can move it there — unlike `groverProgram`/`shor`,
whose `ensures` could be (and were) repaired as writers.  The `none` arm itself has to be
corrected; that is what `QParamMeaning.lean`'s own §1c docstring prescribes and what its dangling
pointer to the never-written `specTripleStabilises` was for. -/

qparmspec_def gadgetPaperReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog" for "gadgetPaper"

/-- ★ the `∀α` binder, and nothing else. -/
theorem gadgetPaper_binders : gadgetPaperReq.binders.map Prod.fst = ["α"] := rfl

/-- ⚠ THE ARM.  `false` = the known-wrong full-`dim` density equality. -/
theorem gadgetPaper_is_on_the_none_arm :
    (gadgetPaperReq.ensures.bind Assertion.asWriter).isSome = false := rfl

/-- ★★ **THE BLOCK CLAIMS TO RESTORE ITS INPUT EXACTLY** — `assumes` IS `ensures`, by `rfl`.
    That is what makes it a measurement-based kickback CANCELLATION and not a state map. -/
theorem gadgetPaper_assumes_eq_ensures : gadgetPaperReq.assumes = gadgetPaperReq.ensures := rfl

theorem gadgetPaper_present :
    (gadgetPaperReq.assumes.isSome && gadgetPaperReq.ensures.isSome) = true := rfl

#print axioms gadgetPaper_binders
#print axioms gadgetPaper_is_on_the_none_arm
#print axioms gadgetPaper_assumes_eq_ensures

end FormalRV.QParamSpec.CorpusPrimer
