import FormalRV.QParamSpecPPM.ScopedPackets.RzTruncationPacket

/-!
# Symbolic Rz loop from one reusable packet

This module produces a symbolic Rz loop (`source`, compiled to `raw` and resolved to `target`) from one
reusable local packet. The actual compiler, the explicit truncation policy and the scoped allocator all
preserve the loop (`compilation`, `resolution`, `scoping`), and the enclosing approximation is derived by
`Packet.forRange`, including the zero-trip case (`packet`). `nonzero_error` shows that the error is
nonzero for a nonempty loop.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.QParamSpecPPM.RzLadderPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.ApproximateRegionComposition FormalRV.QParamSpecPPM.Junk

def source : Circ := .forRange "i" (.lit 0) (.var "n") (.Rz (.var "q0") (.var "j"))
def raw : QParamPPMAST := (Circ.toQParamPPMAST source).getD .nop
def target : QParamPPMAST := .forRange "i" (.lit 0) (.var "n") .nop
def env (q n j : Nat) : VarEnv := [("q0", q), ("n", n), ("j", j)]
def start : Cursor := ⟨.lit 0, []⟩
def inside : Cursor := ⟨.add (.lit 0) (.mul (.sub (.var "i") (.lit 0))
  (recordPitch "i" (.var "n") (mWidth .nop))), []⟩
def finish : Cursor := ⟨.add (.lit 0) (.mul (.sub (.var "n") (.lit 0))
  (recordPitch "i" (.var "n") (mWidth .nop))), []⟩

theorem compilation : Circ.toQParamPPMAST source = some raw := by decide
theorem resolution : Synthesis.resolve Synthesis.truncate raw = some target := by decide
theorem scoping : ScopedCalls.inlineCallsScoped [] 2 target = some (target, .lit 0) := by decide

noncomputable def compiledCommand (dim n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C _ ↦ Com.useq C Com.cskip) Com.cskip
noncomputable def sourceCommand (dim q n j : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C _ ↦ Com.useq C (RzTruncationPacket.sourceCommand dim q j))
    Com.cskip

theorem junk_id (dim : Nat) (xs : List Nat) (J : DensityMat dim → DensityMat dim) :
    junkFoldL (fun _ ↦ id) xs J = J := by
  induction xs generalizing J with
  | nil => rfl
  | cons k ks ih => simpa only [junkFoldL, Function.id_comp] using! ih J

theorem amp_one (xs : List Nat) (seed : ℝ) : ampFoldL (fun _ ↦ 1) xs seed = seed := by
  induction xs generalizing seed with
  | nil => rfl
  | cons k ks ih => simpa only [ampFoldL, List.foldl_cons, one_mul] using! ih seed

/-- Every runtime index reuses `RzTruncationPacket.packet`. No full-loop channel or error
estimate is assumed. The actual source angle is arbitrary, including values below T depth. -/
theorem packet (gs : GadgetEnv) (dim q n j D M cursor : Nat) (ab mb ma : GExpr)
    (hq : q < D) (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    Packet gs 2 ⟨ab, mb, ma, .lit 0⟩ start finish [] dim (env q n j) 0 D M cursor cursor
      source target (compiledCommand dim n) (sourceCommand dim q n j) id
      ((n : ℝ) * RzTruncationPacket.error j) 1 1 1 := by
  have h := Packet.forRange (gs := gs) (sf := 1) (cfg := ⟨ab, mb, ma, .lit 0⟩)
    (s0 := start) (ae := []) (dim := dim) (env := env q n j) (off := 0)
    (D := D) (M := M) (body := .Rz (.var "q0") (.var "j")) (target := .nop)
    "i" (.lit 0) (.var "n") inside .skip cursor 0
    (fun _ ↦ Com.cskip) (fun _ ↦ RzTruncationPacket.sourceCommand dim q j)
    (fun _ ↦ id) (fun _ ↦ RzTruncationPacket.error j)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (by decide) rfl hD
    (by simpa using! hcursor) hM (by
      intro k _
      simpa [start, inside, env, nexpr_eval] using!
        RzTruncationPacket.packet gs 0 ⟨ab, mb, ma, .lit 0⟩ inside [] dim
          (("i", k) :: env q n j) D M cursor (.var "q0") (.var "j")
          (by simpa [env, nexpr_eval] using! hq) hD hcursor hM)
  simpa [source, target, start, finish, env, nexpr_eval, sourceCommand,
    compiledCommand, junk_id, amp_one, errorFoldL_one] using! h

theorem nonzero_error (n j : Nat) (hn : 0 < n) :
    0 < (n : ℝ) * RzTruncationPacket.error j :=
  mul_pos (Nat.cast_pos.mpr hn) (RzTruncationPacket.error_pos j)

#verify_clean compilation
#verify_clean resolution
#verify_clean scoping
#verify_clean packet
#verify_clean nonzero_error

end FormalRV.QParamSpecPPM.RzLadderPacket
