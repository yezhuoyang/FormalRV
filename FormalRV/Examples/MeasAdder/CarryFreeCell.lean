import FormalRV.Examples.MeasAdder.Proof

/-!
# The release cell of a carry-free measured adder

`gidneyAddNoCarry` of `Gidney2025.prog` ends in one loop whose cell tests its own index: the interior
release while `n-2-k` is positive, the first-cell release when it reaches `0`. `ncCell` is that cell,
and `ncCell_eq_maCells` shows that its two branches are the measured adder's own cells
`maIntRevComAt` and `maFirstRevComAt`, so their mixture ledgers (`MxLC_maIntRev`, `MxLC_maFirstRev`)
apply to it. `foldl_useq_congr` replaces the cells of a loop by cells that agree below the trip count.
-/

set_option autoImplicit false

namespace FormalRV.Examples.MeasAdder

open FormalRV.Framework

/-- the measured-uncompute cell of `gidneyAddNoCarry` at trip `k`: the interior release while
    `n-2-k` is still positive, the first-cell release when it reaches `0`. -/
noncomputable def ncCell (dim off N CB k : Nat) : BaseCom dim :=
  if N - 2 - k = 0 then
    Com.useq (Com.embedU (BaseUCom.CNOT (off + 2) (off + 4)))
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + 2) (off + 3)))
        (Com.useq (Com.embedU (BaseUCom.H (off + 2)))
          (Com.useq (Com.meas (off + 2) (Com.embedU (BaseUCom.X (CB + k))) Com.cskip)
            (Com.meas (CB + k)
              (Com.useq (Com.embedU (BaseUCom.X (off + 1)))
                (Com.useq (Com.embedU
                    (FormalRV.SQIRPort.controlled_Rz (off + 0) (off + 1)
                      (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                  (Com.useq (Com.embedU (BaseUCom.X (off + 1)))
                            (Com.embedU (BaseUCom.X (off + 2))))))
              Com.cskip))))
  else
    Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * (N - 2 - k) + 2))
                                        (off + (3 * ((N - 2 - k) + 1) + 1))))
     (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * (N - 2 - k) + 2))
                                          (off + (3 * ((N - 2 - k) + 1)))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * ((N - 2 - k) - 1) + 2))
                                           (off + (3 * (N - 2 - k) + 2))))
       (relCom dim (off + (3 * (N - 2 - k))) (off + (3 * (N - 2 - k) + 1))
               (off + (3 * (N - 2 - k) + 2)) (CB + k)
               (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))))))

theorem ncCell_eq_maCells (dim off N CB k : Nat) :
    ncCell dim off N CB k
      = if N - 2 - k = 0 then maFirstRevComAt dim off (CB + k)
        else maIntRevComAt dim off (N - 2 - k) (CB + k) := by
  by_cases h : N - 2 - k = 0
  · rw [ncCell, ite_eq_left h, ite_eq_left h]; rfl
  · rw [ncCell, ite_eq_right h, ite_eq_right h]; rfl

/-- two cell families agreeing below the trip count fold alike.  `ncCell` carries its guard, so
    it is not syntactically `maIntRevCom` at any trip; it only agrees with it for `k < J`, and the
    fold over `List.range J` never looks further. -/
theorem foldl_useq_congr {dim : Nat} (g h : Nat → BaseCom dim) (m : Nat)
    (H : ∀ k, k < m → g k = h k) :
    ∀ acc : BaseCom dim,
      (List.range m).foldl (fun a k => Com.useq a (g k)) acc
        = (List.range m).foldl (fun a k => Com.useq a (h k)) acc := by
  induction m with
  | zero => intro acc; rfl
  | succ p ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_nil,
          ih (fun k hk => H k (by omega)) acc, H p (by omega)]

end FormalRV.Examples.MeasAdder
