import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryLadder
import FormalRV.QParamSpecPPM.CertifiedLoopMetadata

/-! The triangular part of the printed QFT, composed from certified rows. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext printedGs)

abbrev count := ShorQftEntryLadder.count

def recordStep : GExpr := recordPitch "i" (.var "m") count.records

def insideSite (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "i" (.lit 0)) (.lit 3))

def insideRecord (record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "i") (.lit 0)) recordStep)

theorem inside_fresh (site : GExpr) (hs : "s" ∉ site.freeVars []) :
    "s" ∉ (insideSite site).freeVars [] := by
  unfold insideSite addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars, mulIndex, loopOrdinal]

theorem hygiene (site : GExpr) (hs : "i" ∉ site.freeVars []) :
    loopLayoutOK "i" (.lit 0) site (.lit 3) = true := by
  simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]

theorem footprint : loopFootprint "i" (.var "m") count.after.next = some (.lit 3) := by
  qppm_kernel_rfl

theorem bounded : (FormalRV.QParam.ExprBounds.upperBound "i" (.var "m")
    count.records).isSome = true := by qppm_kernel_rfl

noncomputable def child (dim D R M : Nat) (off : GExpr) (s : Scope) (a : Cursor) :=
  if hs : "s" ∉ s.next.freeVars [] then some (ShorQftEntryLadder.body dim D R M s a off hs)
  else none

noncomputable def build (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr) :=
  CertifiedPacket.deriveLoop (s0 := s) (r0 := a) false "i" (.lit 0) (.var "m") count
    (child dim D R M off)

theorem builds (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :
    (build dim D R M s a off).isSome = true := by
  let c := ShorQftEntryLadder.body dim D R M
    ⟨insideSite s.next, []⟩ ⟨insideRecord a.base, a.cmap⟩ off (inside_fresh s.next hs)
  unfold build
  refine CertifiedPacket.deriveLoop_isSome (ctx := printedContext dim D R M)
    (sf := 30) (tf := 126) (s0 := s) (r0 := a) "i" (.lit 0) (.var "m") count
    (child dim D R M off) (.lit 3) footprint (hygiene s.next hi) c ?_
    (ShorQftEntryLadder.width_same ..) ?_
  · change child dim D R M off ⟨insideSite s.next, []⟩
      ⟨insideRecord a.base, a.cmap⟩ = some c
    unfold child
    rw [dif_pos (inside_fresh s.next hs)]
  · change (FormalRV.QParam.ExprBounds.upperBound "i" (.var "m") c.width).isSome = true
    rw [ShorQftEntryLadder.width_same]
    exact bounded

noncomputable def certificate (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :=
  (build dim D R M s a off).get (builds dim D R M s a off hi hs)

def exitScope (site : GExpr) : Scope :=
  ⟨addIndex site (mulIndex (.sub (.var "m") (.lit 0)) (.lit 3)), []⟩

def exitRecords (a : Cursor) : Cursor :=
  ⟨.add a.base (.mul (.sub (.var "m") (.lit 0)) recordStep), a.cmap⟩

theorem exits (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :
    (certificate dim D R M s a off hi hs).packet.after = exitScope s.next ∧
      (certificate dim D R M s a off hi hs).packet.records = exitRecords a := by
  let c := ShorQftEntryLadder.body dim D R M
    ⟨insideSite s.next, []⟩ ⟨insideRecord a.base, a.cmap⟩ off (inside_fresh s.next hs)
  have hc : child dim D R M off ⟨insideSite s.next, []⟩
      ⟨insideRecord a.base, a.cmap⟩ = some c := by
    unfold child
    rw [dif_pos (inside_fresh s.next hs)]
  have hb : (FormalRV.QParam.ExprBounds.upperBound "i" (.var "m") c.width).isSome =
      true := by rw [ShorQftEntryLadder.width_same]; exact bounded
  exact CertifiedPacket.deriveLoop_metadata (ctx := printedContext dim D R M)
    (sf := 30) (tf := 126) (s0 := s) (r0 := a) "i" (.lit 0) (.var "m") count
    (child dim D R M off) (.lit 3) footprint (hygiene s.next hi) c hc
    (ShorQftEntryLadder.width_same ..) hb (certificate dim D R M s a off hi hs)
    (Option.some_get _).symm

theorem exit_fresh (site : GExpr) (hs : "i" ∉ site.freeVars []) :
    "i" ∉ (exitScope site).next.freeVars [] := by
  unfold exitScope addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars, mulIndex]

#verify_clean inside_fresh
#verify_clean hygiene
#verify_clean footprint
#verify_clean bounded
#verify_clean builds
#verify_clean certificate
#verify_clean exits
#verify_clean exit_fresh
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward
