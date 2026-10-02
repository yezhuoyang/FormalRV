import FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraCallHierarchy

/-! Three resource-function levels of the real relocated Cuccaro adder. Every definition is
pinned to derivation from the saved body; the endpoint compares the resulting expressions
with the actual scoped adder, including both reserved arms of each parameter branch. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraAdderHierarchy

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open FormalRV.QParamSpec.QParamSpec ResourceExpressions ResourceUsage
open EkeraCallHierarchy

def maj : PPMGadget := (file.gadgets.find? (fun g ↦ g.name == "cuccaroMAJ")).get (by rfl)
def uma : PPMGadget := (file.gadgets.find? (fun g ↦ g.name == "cuccaroUMA")).get (by rfl)
def forward : PPMGadget := (file.gadgets.find? (fun g ↦ g.name == "relocMajChain")).get (by rfl)
def backward : PPMGadget :=
  (file.gadgets.find? (fun g ↦ g.name == "relocUmaChainRev")).get (by rfl)
def majNames := resourceNames maj
def umaNames := resourceNames uma
def forwardNames := resourceNames forward
def backwardNames := resourceNames backward
def majExpr : Counts := (derive allNames none maj.body).toOption.get (by rfl)
def umaExpr : Counts := (derive allNames none uma.body).toOption.get (by rfl)
def forwardExpr : Counts := (derive allNames none forward.body).toOption.get (by rfl)
def backwardExpr : Counts := (derive allNames none backward.body).toOption.get (by rfl)

theorem leaf_generation : majExpr = ⟨.lit 50, .lit 50, .lit 7, .lit 0⟩ ∧
    umaExpr = ⟨.lit 50, .lit 50, .lit 7, .lit 0⟩ := ⟨rfl, rfl⟩

theorem definition_pins :
    majNames.OperationDefinitions defs majExpr ∧ umaNames.OperationDefinitions defs umaExpr ∧
    forwardNames.OperationDefinitions defs forwardExpr ∧
    backwardNames.OperationDefinitions defs backwardExpr :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem maj_application (fuel : Nat) (c : Ctx) (a b cin : SExpr) :
    (majNames.apply [a, b, cin]).Value defs (fuel+1) c ⟨50, 50, 7⟩ := by
  apply majNames.apply_composed_value defs majExpr definition_pins.1 rfl [a, b, cin] rfl
  rw [leaf_generation.1]
  simp [Counts.Value, evalF_lit_any]

theorem uma_application (fuel : Nat) (c : Ctx) (a b cin : SExpr) :
    (umaNames.apply [a, b, cin]).Value defs (fuel+1) c ⟨50, 50, 7⟩ := by
  apply umaNames.apply_composed_value defs umaExpr definition_pins.2.1 rfl [a, b, cin] rfl
  rw [leaf_generation.2]
  simp [Counts.Value, evalF_lit_any]

def firstArgs : List SExpr :=
  [.add (.var "addBase") (.var "n"), .var "accBase", .var "addBase"]
def forwardArgs : List SExpr :=
  [.max (.lit 0) (.sub (.add (.var "addBase") (.var "k")) (.lit 1)),
    .add (.var "accBase") (.var "k"), .add (.var "addBase") (.var "k")]
def backwardIndex (name : String) (offset : Nat) : SExpr :=
  .max (.lit 0) (.sub (.max (.lit 0) (.sub (.add (.var name) (.var "n")) (.lit offset)))
    (.var "k"))
def backwardArgs : List SExpr :=
  [backwardIndex "addBase" 2, backwardIndex "accBase" 1, backwardIndex "addBase" 1]

theorem chain_shapes :
    forwardExpr = ((majNames.apply firstArgs).add (majNames.apply forwardArgs)).interval
      "k" (.lit 0) (.var "n") ∧
    backwardExpr = ((umaNames.apply firstArgs).add (umaNames.apply backwardArgs)).interval
      "k" (.lit 0) (.var "n") := ⟨rfl, rfl⟩

private theorem chain_value (fuel n : Nat) (c : Ctx) (body : Counts)
    (hn : c.lookupVar "n" = (n : ℂ))
    (hb : ∀ k : Nat, body.Value defs fuel (c.withVar "k" (k : ℂ)) ⟨100, 100, 14⟩) :
    (body.interval "k" (.lit 0) (.var "n")).Value defs fuel c ⟨100*n, 100*n, 14*n⟩ := by
  have hv := Counts.Value.interval "k" (.lit 0) (.var "n") body 0 n
    (fun _ ↦ ⟨100, 100, 14⟩) (by simp [evalF_lit_any])
    ((evalF_var_any defs fuel c "n").trans hn) hb
  simpa [Nat.mul_comm] using hv

theorem forward_body_value (fuel n : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ)) :
    forwardExpr.Value defs (fuel+1) c ⟨100*n, 100*n, 14*n⟩ := by
  rw [chain_shapes.1]
  apply chain_value _ _ _ _ hn
  intro k
  exact (maj_application fuel _ _ _ _).add (maj_application fuel _ _ _ _)

theorem backward_body_value (fuel n : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ)) :
    backwardExpr.Value defs (fuel+1) c ⟨100*n, 100*n, 14*n⟩ := by
  rw [chain_shapes.2]
  apply chain_value _ _ _ _ hn
  intro k
  exact (uma_application fuel _ _ _ _).add (uma_application fuel _ _ _ _)

theorem forward_application (fuel n : Nat) (c : Ctx) (width acc add : SExpr)
    (hn : SExpr.evalF defs (fuel+1) c width = (n : ℂ)) :
    (forwardNames.apply [width, acc, add]).Value defs (fuel+2) c ⟨100*n, 100*n, 14*n⟩ := by
  apply forwardNames.apply_composed_value defs forwardExpr definition_pins.2.2.1 rfl
    [width, acc, add] rfl (fuel+1) c _
  apply forward_body_value
  exact hn

theorem backward_application (fuel n : Nat) (c : Ctx) (width acc add : SExpr)
    (hn : SExpr.evalF defs (fuel+1) c width = (n : ℂ)) :
    (backwardNames.apply [width, acc, add]).Value defs (fuel+2) c ⟨100*n, 100*n, 14*n⟩ := by
  apply backwardNames.apply_composed_value defs backwardExpr definition_pins.2.2.2 rfl
    [width, acc, add] rfl (fuel+1) c _
  apply backward_body_value
  exact hn

theorem adder_body_value (fuel n : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ)) :
    adderExpr.Value defs (fuel+2) c ⟨200*n, 200*n, 28*n⟩ := by
  have hv := (evalF_var_any defs (fuel+1) c "n").trans hn
  have h := (forward_application fuel n c (.var "n") (.var "accBase") (.var "addBase") hv).add
    (backward_application fuel n c (.var "n") (.var "accBase") (.var "addBase") hv)
  convert h using 1 <;> simp [Cost.add] <;> omega

theorem adder_application (fuel n : Nat) (c : Ctx) (width acc add : SExpr)
    (hn : SExpr.evalF defs (fuel+2) c width = (n : ℂ)) :
    (adderNames.apply [width, acc, add]).Value defs (fuel+3) c ⟨200*n, 200*n, 28*n⟩ := by
  apply adderNames.apply_composed_value defs adderExpr EkeraCallHierarchy.definition_pins.2.2 rfl
    [width, acc, add] rfl (fuel+2) c _
  apply adder_body_value
  exact hn

theorem adder_reserved_value (fuel : Nat) (c : Ctx) (env : VarEnv) (ae : ArrEnv)
    (hn : c.lookupVar "n" = ((.var "n" : GExpr).eval env ae : ℂ)) :
    (adderNames.apply [.var "n", .var "accBase", .var "addBase"]).Value defs (fuel+3) c
      (reserved env ae adderOut.1) := by
  rw [adder_counts]
  exact adder_application fuel _ c _ _ _ ((evalF_var_any _ _ _ _).trans hn)

#verify_clean leaf_generation
#verify_clean definition_pins
#verify_clean maj_application
#verify_clean uma_application
#verify_clean chain_shapes
#verify_clean forward_body_value
#verify_clean backward_body_value
#verify_clean forward_application
#verify_clean backward_application
#verify_clean adder_body_value
#verify_clean adder_application
#verify_clean adder_reserved_value

end FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraAdderHierarchy
