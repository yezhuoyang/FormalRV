import FormalRV.Descent.Passes.CczLeaf.Program

/-!
# The library's compilation, gadget by gadget

`compileGadgetsW` compiles a library one gadget after another, each body on its own.  A statement
that a stored library is the compilation of a source library can therefore be checked one gadget at
a time and put together here: `compiledAt` is the compilation of the gadget at a position, and
`compileGadgetsW_of_compiledAt` gives the whole library's from every position's.

The kernel check of a whole library at once holds every compiled body in memory together; on a
library of 80 gadgets and two megabytes of output (IonQ 2026) it exceeds the worker's memory, while
each gadget alone takes seconds.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

/-- The compilation of the gadget at position `i` of a library: its name and formals, and the
printed compilation of its body. -/
def compiledAt (ccz : Bool) (tof : TofForm) (gs : GadgetEnv) (i : Nat) : Option PPMGadget :=
  gs[i]?.bind fun g ↦ (compileKW ccz tof g.body).map fun T ↦ ⟨g.name, g.params, printed T⟩

theorem compiledAt_zero (ccz : Bool) (tof : TofForm) (g : GadgetDef) (gs : GadgetEnv) :
    compiledAt ccz tof (g :: gs) 0 =
      (compileKW ccz tof g.body).map fun T ↦ ⟨g.name, g.params, printed T⟩ := rfl

theorem compiledAt_succ (ccz : Bool) (tof : TofForm) (g : GadgetDef) (gs : GadgetEnv) (i : Nat) :
    compiledAt ccz tof (g :: gs) (i + 1) = compiledAt ccz tof gs i := rfl

/-- **A library is compiled when each of its gadgets is.**  If the stored library has as many
gadgets as the source and the gadget at every position is the compilation of the source gadget
there, the stored library is the compilation of the source library. -/
theorem compileGadgetsW_of_compiledAt (ccz : Bool) (tof : TofForm) :
    ∀ (gs : GadgetEnv) (ts : List PPMGadget), gs.length = ts.length →
      (∀ i, i < gs.length → compiledAt ccz tof gs i = ts[i]?) →
      compileGadgetsW ccz tof gs = some ts
  | [], ts, hlen, _ => by
      cases ts with
      | nil => rfl
      | cons t ts => simp at hlen
  | g :: gs, ts, hlen, h => by
      cases ts with
      | nil => simp at hlen
      | cons t ts =>
        have h0 := h 0 (by simp)
        rw [compiledAt_zero] at h0
        simp only [List.getElem?_cons_zero] at h0
        have htail : compileGadgetsW ccz tof gs = some ts :=
          compileGadgetsW_of_compiledAt ccz tof gs ts (by simpa using! hlen) (fun i hi ↦ by
            have := h (i + 1) (by simpa using! hi)
            rw [compiledAt_succ] at this
            simpa using! this)
        cases hc : compileKW ccz tof g.body with
        | none => rw [hc] at h0; simp at h0
        | some T =>
          rw [hc] at h0
          simp only [Option.map_some, Option.some.injEq] at h0
          simp only [compileGadgetsW, hc, htail, h0]

#verify_clean compileGadgetsW_of_compiledAt

end FormalRV.Descent.Passes
