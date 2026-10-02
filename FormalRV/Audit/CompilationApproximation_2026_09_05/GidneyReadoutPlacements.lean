import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedRows

/-! Explicit parametric layout constructors for caller reuse. In particular, stride-three
Shor release bands need no new compiler or semantic proof. Earlier contiguous certificates
remain unchanged. None of these constructors assumes a source or target semantic theorem. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacements

open GidneyReadoutLayout

def after (width base stride gap : Nat) (hs : 0 < stride) : Layout where
  width := width
  base := base
  stride := stride
  recordBase := base+stride*width+gap
  dataEnd := base+stride*width+gap+width
  stride_pos := hs
  data_fit := by omega
  record_fit := le_rfl
  separate := by
    intro i hi j hj
    have h := Nat.mul_lt_mul_of_pos_left hi hs
    omega

def before (width base stride cb : Nat) (hs : 0 < stride) (hc : cb+width ≤ base) : Layout where
  width := width
  base := base
  stride := stride
  recordBase := cb
  dataEnd := base+stride*width
  stride_pos := hs
  data_fit := le_rfl
  record_fit := by omega
  separate := by
    intro i hi j hj
    omega

def interleaved (width : Nat) : Layout where
  width := width
  base := 0
  stride := width+1
  recordBase := 1
  dataEnd := (width+1)*width+(width+1)
  stride_pos := by omega
  data_fit := by omega
  record_fit := by omega
  separate := by
    intro i hi j hj
    by_cases hz : i = 0
    · subst i
      simp only [Nat.mul_zero,Nat.zero_add]
      omega
    · have h := Nat.mul_le_mul_left (width+1) (show 1 ≤ i by omega)
      simp only [Nat.mul_one] at h
      omega

def shor_release (width registerBase gap : Nat) : Layout :=
  after width (registerBase+1) 3 gap (by decide)

theorem shor_parameters (width registerBase gap : Nat) :
    (shor_release width registerBase gap).values =
      [("W",width),("base",registerBase+1),("stride",3),
        ("cb",registerBase+1+3*width+gap)] := rfl

theorem contiguous_parameters (width : Nat) :
    (after width 0 1 0 (by decide)).values = GidneyReadoutProduction.parameters width := by
  simp [after,Layout.values,GidneyReadoutProduction.parameters]

theorem contiguous_workspace (width : Nat) :
    (after width 0 1 0 (by decide)).syndrome = 14*width := by
  simp [after,Layout.syndrome]
  omega

#verify_clean after
#verify_clean before
#verify_clean interleaved
#verify_clean shor_release
#verify_clean shor_parameters
#verify_clean contiguous_parameters
#verify_clean contiguous_workspace

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacements
