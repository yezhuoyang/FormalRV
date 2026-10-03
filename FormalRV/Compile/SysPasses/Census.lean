import FormalRV.Compile.SysPasses.Keep

/-!
# The demand census counts executed operations (checker L2)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.7.  OCaml: `Sysc_listing.listing_census`,
`qec_census`, `demand`.

L2 compares, per unit and per kind of work (extraction rounds, decoded bits, magic requests,
calls), the listing's census with the `.qec`'s demand.  A census is computed on the program's
structure: an operation counts once, a sequence adds, a loop multiplies by its trip count, a
guard counts its body when taken.  `census_eq`: on the model of `Keep` (one parameter point,
guards resolved) that structural count is exactly the number of executed operations of the kind,
so "census of the listing ≥ demand" means the listing executes at least the demanded work.

`census_keeps`: a pass related by K6's judgement keeps every census, so L2's verdict on the
listing carries back to the allocated program.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Census

open FormalRV.Compile.SysPasses.Keep

variable {α : Type}

mutual
/-- The census of one kind of work, on the program's structure. -/
def census (key : α → Bool) : Prog α → ℕ
  | .op a => if key a then 1 else 0
  | .seq ps => censusL key ps
  | .loop n b => n * census key b
  | .guard t b => if t then census key b else 0

def censusL (key : α → Bool) : List (Prog α) → ℕ
  | [] => 0
  | p :: ps => census key p + censusL key ps
end

mutual
/-- The structural census is the number of executed operations of the kind. -/
theorem census_eq (key : α → Bool) : (p : Prog α) → census key p = (run p).countP key
  | .op a => by cases h : key a <;> simp [census, run, h]
  | .seq ps => by simp only [census, run]; exact censusL_eq key ps
  | .loop n b => by
      simp only [census, run]
      rw [census_eq key b]
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Nat.succ_mul, List.replicate_succ, List.flatten_cons, List.countP_append, ← ih]
          omega
  | .guard t b => by
      cases t <;> simp [census, run, census_eq key b]

theorem censusL_eq (key : α → Bool) : (ps : List (Prog α)) → censusL key ps = (runs ps).countP key
  | [] => by simp [censusL, runs]
  | p :: ps => by simp [censusL, runs, List.countP_append, census_eq key p, censusL_eq key ps]
end

/-- K6's judgement keeps every census. -/
theorem census_keeps (key : α → Bool) {p q : Prog α} (h : Keeps p q) :
    census key p = census key q := by
  rw [census_eq, census_eq]
  exact (keeps_ops h).countP_eq key

end FormalRV.Compile.SysPasses.Census
