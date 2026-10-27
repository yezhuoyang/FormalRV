import FormalRV.QParamSpecSys.Core.RangeEncoding
import FormalRV.QParamSpecSys.Execution.Lifetimes

/-!
# Exact physical addresses for counted spans

This module gives exact physical addresses for the compiler's counted spans. `encode` is the raw ranged
branch of the OCaml `site_block`, and `encode_keys`, `encode_length`, `encode_unique`, `singleton_keys`,
`mem_keys` and `valid_span` describe its keys; `counted` builds the allocation or release of a span
(`counted_shape`, `allocated_keys`, `released_keys`), and `disjoint_spans` composes reserved intervals
locally. These local transport facts are independent of scheduling. Shape acceptance is separate from
readiness, resource admission and quantum initialization. A zero count denotes no keys and cannot be a
reached allocation.
-/

namespace FormalRV.Compile.SystemSites

open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys

/-- Raw ranged branch of OCaml `site_block`, before arithmetic simplification. -/
def encode (reg : Reg) (base count : IdxExpr) : Site :=
  ⟨reg, .add base (.sub (.lit 1) count), some (.sub (.add base count) (.lit 1)), none⟩

theorem encode_keys (env : String → Nat) (fallback : Nat) (reg : Reg)
    (base count : IdxExpr) :
    siteKeysAt env fallback (encode reg base count) =
      (List.range (count.eval env)).map (fun i ↦ (reg, base.eval env + i)) :=
  RangeEncoding.keys reg (base.eval env) (count.eval env)

theorem encode_length (env : String → Nat) (fallback : Nat) (reg : Reg)
    (base count : IdxExpr) :
    (siteKeysAt env fallback (encode reg base count)).length = count.eval env := by
  simp [encode_keys]

theorem encode_unique (env : String → Nat) (fallback : Nat) (reg : Reg)
    (base count : IdxExpr) :
    (siteKeysAt env fallback (encode reg base count)).Nodup := by
  rw [encode_keys]
  apply List.Nodup.map _ List.nodup_range
  intro a b same
  have indices := congrArg Prod.snd same
  change base.eval env + a = base.eval env + b at indices
  omega

/-- Literal singleton elision in the printer preserves ordinary operand addresses. -/
theorem singleton_keys (env : String → Nat) (reg : Reg) (base : IdxExpr) :
    siteKeysAt env 1 (encode reg base (.lit 1)) =
      siteKeysAt env 1 ⟨reg, base, none, none⟩ := by
  rw [encode_keys]
  simp [siteKeysAt, nexpr_eval]

/-- Every emitted key is within the source's half-open span; declaration bounds follow locally. -/
theorem mem_keys (env : String → Nat) (fallback : Nat) (reg : Reg)
    (base count : IdxExpr) (key : Reg × Nat) :
    key ∈ siteKeysAt env fallback (encode reg base count) ↔
      key.1 = reg ∧ base.eval env ≤ key.2 ∧ key.2 < base.eval env + count.eval env := by
  rw [encode_keys, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have bound := List.mem_range.mp hi
    simp only [Prod.fst, Prod.snd]
    exact ⟨trivial, by omega, by omega⟩
  · rintro ⟨regEq, lo, hi⟩
    refine ⟨key.2 - base.eval env, List.mem_range.mpr (by omega), ?_⟩
    apply Prod.ext
    · exact regEq.symm
    · simp only [Prod.snd]
      omega

/-- Nonempty source spans are exactly the physical spans accepted by shape validation. -/
theorem valid_span (env : String → Nat) (fallback : Nat) (reg : Reg)
    (base count : IdxExpr) :
    Lifetimes.validSites env fallback [encode reg base count] = true ↔ 0 < count.eval env := by
  simp [Lifetimes.validSites, Lifetimes.siteKeys, encode_keys]

def counted (release : Bool) (base count : IdxExpr) (start : Time) : SysOp :=
  { kind := if release then .releaseAncilla count else .requestAncilla count
    qubits := [encode .anc base count]
    startAt := start }

/-- The same exact named span is opened and returned; zero-count instructions are refused. -/
theorem counted_shape (env : String → Nat) (release : Bool) (base count : IdxExpr)
    (start : Time) :
    Lifetimes.shapeOK env (counted release base count start) = true ↔ 0 < count.eval env := by
  have nodup := encode_unique env (count.eval env) .anc base count
  cases release <;>
    simp [counted, Lifetimes.shapeOK, Lifetimes.keysOf, Lifetimes.siteKeys,
      Lifetimes.workspaceKeys, Lifetimes.unique, nodup, encode_length, valid_span]

theorem allocated_keys (env : String → Nat) (base count : IdxExpr) (start : Time) :
    Lifetimes.allocationKeys env (counted false base count start) =
      (List.range (count.eval env)).map (fun i ↦ (Reg.anc, base.eval env + i)) := by
  simp [Lifetimes.allocationKeys, Lifetimes.keysOf, Lifetimes.siteKeys, counted, encode_keys]

theorem released_keys (env : String → Nat) (base count : IdxExpr) (start : Time) :
    Lifetimes.releasedKeys env (counted true base count start) =
      (List.range (count.eval env)).map (fun i ↦ (Reg.anc, base.eval env + i)) := by
  simp [Lifetimes.releasedKeys, Lifetimes.keysOf, Lifetimes.siteKeys, counted, encode_keys]

/-- Reserved name intervals compose locally, without expanding either caller's qubit list. -/
theorem disjoint_spans (env : String → Nat) (reg : Reg) (a n b m : IdxExpr)
    (apart : a.eval env + n.eval env ≤ b.eval env) :
    List.Disjoint (siteKeysAt env 1 (encode reg a n))
      (siteKeysAt env 1 (encode reg b m)) := by
  intro key left right
  have hi := ((mem_keys env 1 reg a n key).mp left).2.2
  have lo := ((mem_keys env 1 reg b m key).mp right).2.1
  omega

#verify_clean encode_keys
#verify_clean encode_length
#verify_clean encode_unique
#verify_clean singleton_keys
#verify_clean mem_keys
#verify_clean valid_span
#verify_clean counted_shape
#verify_clean allocated_keys
#verify_clean released_keys
#verify_clean disjoint_spans

end FormalRV.Compile.SystemSites
