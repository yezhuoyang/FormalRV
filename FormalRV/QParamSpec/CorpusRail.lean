/-
  FormalRV.QParamSpec.CorpusRail — ★★★★★★ **THE ONE PROOF PATH, WRITTEN ONCE.**

  ⚠⚠ Owner directive (2026-08-22): *"keep consolidat[ing] the unique proof path: `Circ → elabAt →
  toBaseCom → c_eval`, also the unique way to bind the parsed program/spec with the proof. Make it
  as simple and elegant as possible."*  This file IS that path.  Nothing else may re-derive it —
  `one-canonical-proof-path-no-second-rail`.

  ★ THE PATH, IN FOUR STEPS, AND WHERE EACH ONE LIVES:

  | # | step                                   | what does it            | where               |
  |---|----------------------------------------|-------------------------|---------------------|
  | 1 | `.prog` text ⟶ `Circ` + `SpecBlock`   | `prog_env`/`qparmspec_*`| `QParamFromProg`    |
  | 2 | parametric `Circ` ⟶ ground `Circ`     | `elabAt genv aenv fuel` | `QParam.Elab`       |
  | 3 | ground `Circ` ⟶ `Option (BaseCom dim)`| `Circ.toBaseCom`        | `GateLangLower`     |
  | 4 | `BaseCom` ⟶ density semantics         | `c_eval`                | `Core/DensitySem`   |

  Steps 1–3 are pinned per gadget by `rfl` (`X_body`, `X_elab`, `X_lower`).  Step 4 is where the
  MATHEMATICS is, and everything mathematical about a BASIS-writer row funnels through exactly one
  theorem here: `c_eval_pure_of_basis_action`.

  ★★ WHY ONE RULE AND NOT ONE PER GATE.  Before this file, `deferMz` needed a CNOT lemma and `MAJ`
  would have needed a Toffoli lemma with the same six lines of proof.  The content is not the gate
  — it is that *a unitary with a known basis action relabels a pure basis outer product*.  Stated
  once over an arbitrary `BaseUCom`, every gate is a two-line corollary.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParamMeaning
import FormalRV.Arithmetic.Correctness

namespace FormalRV.QParamSpec.CorpusRail

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix FormalRV.BQAlgo

/-! ## §1 ★★★★★★ THE RULE

Everything a basis-writer row needs from the density semantics. -/

/-- ★★★★★★ **A UNITARY WITH A KNOWN BASIS ACTION RELABELS A PURE BASIS OUTER PRODUCT.**

This is the whole of step 4 for a basis row.  `c_eval` of an `embedU` is `U ρ Uᴴ`; when `ρ` is
`|f⟩⟨f|` and `U|f⟩ = |f'⟩`, the result is `|f'⟩⟨f'|` — no superposition is ever created, so no
amplitude bookkeeping is needed anywhere downstream.

★ Every gate below is a corollary.  Adding a new gate to the rail means supplying its
`gate_*_acts_on_basis` and NOTHING else. -/
theorem c_eval_pure_of_basis_action {dim : Nat} (U : BaseUCom dim) (f f' : BasisFn)
    (h : uc_eval U * f_to_vec dim f = f_to_vec dim f') :
    c_eval (Com.embedU U) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim f' * (f_to_vec dim f')ᴴ := by
  rw [c_eval_embedU_pure, h]

/-! ## §2 THE GATES — each a two-line instance of §1

⚠ These are the ONLY place `Gate.toUCom_*` is unfolded on the corpus rail.  A row that reaches for
`gate_cx_acts_on_basis` directly is building a second rail. -/

/-- CNOT: XOR the control into the target. -/
theorem c_eval_cx_basis (dim c t : Nat) (hc : c < dim) (ht : t < dim) (hne : c ≠ t) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CNOT c t)) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (update f t (xor (f t) (f c)))
          * (f_to_vec dim (update f t (xor (f t) (f c))))ᴴ :=
  c_eval_pure_of_basis_action _ _ _ (by
    rw [← Gate.toUCom_CX dim c t]; exact gate_cx_acts_on_basis dim c t hc ht hne f)

/-- Toffoli: XOR the AND of the two controls into the target. -/
theorem c_eval_ccx_basis (dim a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CCX a b c)) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (update f c (xor (f c) (f a && f b)))
          * (f_to_vec dim (update f c (xor (f c) (f a && f b))))ᴴ :=
  c_eval_pure_of_basis_action _ _ _ (by
    rw [← Gate.toUCom_CCX dim a b c]
    exact gate_ccx_acts_on_basis dim a b c ha hb hc hab hac hbc f)

/-- X: flip the wire. -/
theorem c_eval_x_basis (dim n : Nat) (h : n < dim) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.X n)) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (update f n (!f n)) * (f_to_vec dim (update f n (!f n)))ᴴ :=
  c_eval_pure_of_basis_action _ _ _ (by
    rw [← Gate.toUCom_X dim n]; exact gate_x_acts_on_basis dim n h f)

/-! ## §3 ★★★ READING A `define` — the ONE way

⚠⚠ **A `define` THAT DOES NOT RESOLVE EVALUATES TO `0`, SILENTLY.**  `SExpr.evalF`'s `.app` arm
returns `0` both when the name is missing from the `DefEnv` and when the fuel runs out
(`QParamExpr.lean:443`), so a row proved against `de = []` would be proving a claim about the
constant `0` and would still be green.  `prog-defines-never-reach-lean` is that bug, already paid
for once.

★ THE RULE: a row that mentions a `define` must be stated with the **parsed** `DefEnv` — the
`qparmspec_defs` constant for its own file — and must unfold it through a `rfl` lookup pin.

★ THE RECIPE, which is the same for every `define` in the corpus (`bit`, `delta`, `popCountBelow`,
`maj3`, `hIter`, `djF`):

```
theorem NAME_lookup : DEFS.find? (fun p => p.1 == "NAME")
    = some ("NAME", { params := [...], body := ... }) := rfl     -- the kernel reduces this

theorem NAME_unfold (fuel : Nat) (c : Ctx) (args...) :
    SExpr.evalF DEFS (fuel+1) c (SExpr.app "NAME" [args...])
      = SExpr.evalF DEFS fuel { c with vars := (params.zip vals) ++ c.vars } BODY := by
  conv_lhs => rw [SExpr.evalF]      -- ⚠ `conv_lhs`: a bare `rw` matches the RHS first
  rw [NAME_lookup]
  rfl
```

⚠ Three traps, each paid for:
* `SExpr.evalF` is WELL-FOUNDED, so the unfold is NOT `rfl` — it needs the equation lemma.
* the `find?` IS `rfl`, but `simp` will NOT do it: `"bit" == "maj3"` is `Bool`-valued, not a
  `Decidable` proposition, so neither `decide` nor `simp +decide` reduces it.  The kernel does.
* `rw [SExpr.evalF]` rewrites the FIRST match, which is on the right-hand side.  Use `conv_lhs`.

★ And `.app` is the ONLY fuel-consuming arm, so a row with a `define` must carry its fuel as
`fuel + k` for `k` at least the call depth — `recursive-defines-are-fuel-bounded`. -/

end FormalRV.QParamSpec.CorpusRail
