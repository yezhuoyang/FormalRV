import FormalRV.Audit.GidneyEkera2021.HoareIQFTRead
import FormalRV.Shor.Program.WiresFootprint

/-!
# Resource checks for the exact GE2021 IQFT-read draft

The five gate-count fields use the existing resource backbone. The draft's additional
`qubits` field is checked against the number of distinct wires in its resolved, call-free
body. This is the grammar's touched-wire metric, including control wires. It is not the
declared wire extent. The global `resourceIsFullyMeant` gate still has no `qubits` adapter;
these explicit footprint facts do not claim that the global `specSat` judgment accepts it.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTReadResources

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoareIQFTRead
open FormalRV.Audit.GidneyEkera2021.ResourceProof
  (idealReadCost tIdealRead_value cliffIdealRead_value rotIdealRead_value
    gIdealIQFTRead_elab_cost)
open FormalRV.QParam (elabAt)

/-- One stage touches its target and every preceding ladder control. -/
theorem cell_wires_iff (wExp expWire mv nA j q : Nat) :
    q ∈ (iqrCell wExp expWire mv nA).wires [("i", j)] [] ↔
      expWire + iqrFloor wExp mv nA ≤ q ∧ q ≤ expWire + mv * wExp + j := by
  unfold iqrCell
  rw [Circ.wires_seq, List.mem_append, Circ.mem_wires_forRange_iff]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, BEq.rfl, Option.map_some,
    Option.getD_some, Circ.wires, List.mem_cons, List.not_mem_nil, or_false,
    show ("u" == "i") = false from rfl]
  have hfloor := iqrFloor_le wExp mv nA
  change (∃ k < mv * wExp + j - iqrFloor wExp mv nA,
      q = expWire + (iqrFloor wExp mv nA + k) ∨ q = expWire + mv * wExp + j) ∨
      q = expWire + mv * wExp + j ↔ _
  constructor
  · rintro (⟨k, hk, hq | hq⟩ | hq) <;> omega
  · intro hq
    by_cases heq : q = expWire + mv * wExp + j
    · exact Or.inr heq
    · exact Or.inl ⟨q - (expWire + iqrFloor wExp mv nA), by omega, Or.inl (by omega)⟩

/-- The increasing ladder stages cover one interval whenever the draft requires `wExp > 0`. -/
theorem loop_wires_iff (wExp expWire mv nA q : Nat) (hw : 0 < wExp) :
    q ∈ (Circ.forRange "i" (.lit 0) (.lit wExp) (iqrCell wExp expWire mv nA)).wires [] [] ↔
      expWire + iqrFloor wExp mv nA ≤ q ∧ q < expWire + (mv + 1) * wExp := by
  rw [Circ.mem_wires_forRange_iff]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero, Nat.zero_add, cell_wires_iff]
  rw [Nat.add_mul, Nat.one_mul]
  constructor
  · rintro ⟨j, hj, hq⟩
    omega
  · intro hq
    exact ⟨wExp - 1, by omega, by omega⟩

theorem loop_wire_count (wExp expWire mv nA : Nat) (hw : 0 < wExp) :
    ((Circ.forRange "i" (.lit 0) (.lit wExp) (iqrCell wExp expWire mv nA)).wires
      [] []).toFinset.card =
      iqrDepth wExp mv nA + wExp := by
  have hset :
      ((Circ.forRange "i" (.lit 0) (.lit wExp) (iqrCell wExp expWire mv nA)).wires [] []).toFinset =
        Finset.Ico (expWire + iqrFloor wExp mv nA) (expWire + (mv + 1) * wExp) := by
    ext q
    simp only [List.mem_toFinset, Finset.mem_Ico, loop_wires_iff wExp expWire mv nA q hw]
  rw [hset, Nat.card_Ico]
  have hfloor := iqrFloor_le wExp mv nA
  simp only [iqrDepth, Nat.add_mul, Nat.one_mul]
  omega

/-- A source lookup and exact substitution connect the footprint to the checked draft body. -/
theorem draft_body_wire_count (wExp expWire mv nA : Nat) (hw : 0 < wExp) :
    ∃ d : GadgetDef, GadgetEnv.find draftGadgets "gIdealIQFTRead" = some d ∧
      ((d.body.substE (d.params.zip [.lit wExp, .lit expWire, .lit mv, .lit nA])).wires
        [] []).toFinset.card =
        iqrDepth wExp mv nA + wExp := by
  obtain ⟨d, hd, hbody⟩ := iqr_body_subst wExp expWire mv nA []
    (.lit wExp) (.lit expWire) (.lit mv) (.lit nA) rfl rfl rfl rfl
  refine ⟨d, ?_, ?_⟩
  · simpa only [draft_gadgets] using hd
  · simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.map_cons, List.map_nil] at hbody
    rw [hbody]
    exact loop_wire_count wExp expWire mv nA hw

theorem draft_resource_shape : draftRead.resource =
    [(ResKey.toffoli, .lit 0),
     (.t, .app "tIdealRead" [.var "wExp", .var "nA", .var "m"]),
     (.clifford, .app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"]),
     (.rot, .app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]),
     (.meas, .lit 0), (.qubits, iqrLAD.add (.var "wExp"))] := rfl

/-- The existing count checker verifies exactly the five gate-count fields. -/
theorem draft_five_gate_counts (F wExp expWire mv nA : Nat) (c : Ctx)
    (h : IQRParamsAt c wExp expWire mv nA) :
    specCostOK draftRead draftDefs (F + 3) c (idealReadCost wExp nA mv) := by
  rw [draft_definitions]
  have hw : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((wExp : Nat) : ℂ) := by
    intro f
    rw [evalF_var_any, h.lw]
  have hn : ∀ f, SExpr.evalF geDefs f c (.var "nA") = ((nA : Nat) : ℂ) := by
    intro f
    rw [evalF_var_any, h.ln]
  have hm : ∀ f, SExpr.evalF geDefs f c (.var "m") = ((mv : Nat) : ℂ) := by
    intro f
    rw [evalF_var_any, h.lm]
  intro key val hmem
  rw [draft_resource_shape] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (tIdealRead_value F c _ _ _ wExp nA mv hw hn hm)
  · exact toI_of_natCast_eq (cliffIdealRead_value F c _ _ _ wExp nA mv hw hn hm)
  · exact toI_of_natCast_eq (rotIdealRead_value F c _ _ _ wExp nA mv hw hn hm)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · trivial

/-- The five field values equal the cost of the exact elaborated draft call. -/
theorem draft_call_gate_counts (F wExp expWire mv nA f : Nat) (c : Ctx)
    (eenv lenv : VarEnv) (h : IQRParamsAt c wExp expWire mv nA) :
    SpecCost lenv []
      (elabAt draftGadgets [] (f + 6) eenv
        (Circ.call "gIdealIQFTRead" [.lit wExp, .lit expWire, .lit mv, .lit nA] MapExpr.idM))
      draftRead draftDefs (F + 3) c := by
  refine SpecCost.intro ?_ (draft_five_gate_counts F wExp expWire mv nA c h)
  rw [draft_gadgets]
  exact gIdealIQFTRead_elab_cost eenv lenv f _ _ _ _ MapExpr.idM rfl wExp nA mv rfl rfl rfl

/-- The parsed `qubits` expression evaluates to the independently proved touched-wire count. -/
theorem draft_qubits_value (F wExp expWire mv nA : Nat) (c : Ctx)
    (h : IQRParamsAt c wExp expWire mv nA) (hnA : 0 < nA) :
    SExpr.evalF draftDefs (F + 2) c (iqrLAD.add (.var "wExp")) =
      ((iqrDepth wExp mv nA + wExp : Nat) : ℂ) := by
  rw [draft_definitions]
  exact FormalRV.QParamSpec.BasisRail.valN_add _ _ _ _ _ (iqrDepth wExp mv nA) wExp
    (iqr_eval_LAD F c wExp expWire mv nA h hnA)
    (FormalRV.QParamSpec.BasisRail.valN_var _ _ _ _ _ h.lw)

/-- Both the parsed expression and its counted body are present in the same certificate. -/
theorem draft_qubits_checked (F wExp expWire mv nA : Nat) (c : Ctx)
    (h : IQRParamsAt c wExp expWire mv nA) (hnA : 0 < nA) (hw : 0 < wExp) :
    ∃ d : GadgetDef, GadgetEnv.find draftGadgets "gIdealIQFTRead" = some d ∧
      ∀ e, (ResKey.qubits, e) ∈ draftRead.resource →
        SExpr.evalF draftDefs (F + 2) c e =
          ((((d.body.substE (d.params.zip [.lit wExp, .lit expWire, .lit mv, .lit nA])).wires
            [] []).toFinset.card : Nat) : ℂ) := by
  obtain ⟨d, hd, hcount⟩ := draft_body_wire_count wExp expWire mv nA hw
  refine ⟨d, hd, ?_⟩
  intro e he
  simp only [draft_resource_shape, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
    false_and, or_false, false_or, true_and, reduceCtorEq] at he
  subst e
  rw [hcount]
  exact draft_qubits_value F wExp expWire mv nA c h hnA

#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTReadResources.loop_wire_count
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTReadResources.draft_qubits_checked
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTReadResources.draft_call_gate_counts

end FormalRV.Audit.GidneyEkera2021.HoareIQFTReadResources
