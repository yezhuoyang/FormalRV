import FormalRV.QParamPPM.CczTeleport.Auto.AutoChannel

/-!
# One branch of the `|AutoCCZ>` template, as the channel builds it

`autoK` is the branch operator the channel accumulates: the preparation and the six recorded
measurements (`measKG`), the readout frames, each routing pair's projectors and frames (`pairK`)
and the three doubly guarded frames.  `autoK_eq`: it is `CCZ` on the data times the ancillas'
readout states, scaled — the padded image of `auto_branch_ch` with the preparation of `auto_prep`.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliProductResources
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

theorem rv_zR (w : Fin dim) (s : Bool) : rv dim (zR w s) = projHalf (pad_u dim w σz) s := by
  rw [zR, rv_projHalf, rv_zW]

theorem rv_ifte (p : Bool) (A B : Square dim) : rv dim (if p then A else B) = if p then rv dim A else rv dim B := by
  cases p <;> rfl

/-- The branch operator the channel builds. -/
noncomputable def autoK (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) : Square dim :=
  ifD (mb && mc) (pad_u dim a σz) * (ifD (ma && mc) (pad_u dim b σz) *
    (ifD (ma && mb) (pad_u dim c σz) *
      (pairK p3 q3 (pad_u dim a σz) (pad_u dim b σz) mc w1 w2 ma mb
        (pairK p2 q2 (pad_u dim a σz) (pad_u dim c σz) mb t1 t2 ma mc
          (pairK p1 q1 (pad_u dim b σz) (pad_u dim c σz) ma s1 s2 mb mc
            (ifD sz (pad_u dim c σz) * (ifD sy (pad_u dim b σz) * (ifD sx (pad_u dim a σz) *
              measKG a b c x y z (autoPrepP x y z p1 q1 p2 q2 p3 q3)
                ((((((((), ma), mb), mc), sx), sy), sz))))))))))

/-- The ancillas' readout states of a branch: the `CCZ` state's sites and the routing pairs. -/
noncomputable def autoAnc (x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) : Square dim :=
  rv dim ((xD x sx * (xD y sy * xD z sz)) *
    (junkP p3 q3 mc w1 w2 * (junkP p2 q2 mb t1 t2 * junkP p1 q1 ma s1 s2)))

/-- The branch's scalar. -/
noncomputable def autoW (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) : ℂ :=
  ((1 / 8 : ℂ) * ((Real.sqrt 8 : ℂ))⁻¹) *
    ((kap sx ma * kap sy mb * kap sz mc) * kAuto ma mb mc s1 s2 t1 t2 w1 w2)

/-- The wire-level branch, with the emitted preparation. -/
noncomputable def autoKW (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  zIf a (mb && mc) * (zIf b (ma && mc) * (zIf c (ma && mb) *
    (frW a b mc w1 w2 ma mb * (readP p3 q3 mc w1 w2 *
      (frW a c mb t1 t2 ma mc * (readP p2 q2 mb t1 t2 *
        (frW b c ma s1 s2 mb mc * (readP p1 q1 ma s1 s2 *
          ((zIf c sz * (zIf b sy * zIf a sx)) * (xR z sz * (xR y sy * (xR x sx *
            (zzR c z mc * (zzR b y mb * (zzR a x ma *
              autoPrepW x y z p1 q1 p2 q2 p3 q3)))))))))))))))

theorem autoK_rv {a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim}
    (hcz : (c : Nat) ≠ z) (hby : (b : Nat) ≠ y) (hax : (a : Nat) ≠ x)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) :
    autoK a b c x y z p1 q1 p2 q2 p3 q3 ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 =
      rv dim (autoKW a b c x y z p1 q1 p2 q2 p3 q3 ma mb mc sx sy sz s1 s2 t1 t2 w1 w2) := by
  unfold autoK autoKW measKG pairK frW readP
  simp only [rv_mul, rv_zIf, rv_zR, rv_xR, rv_zzR, rv_autoPrepW hxy hxz hyz, paulis_z1,
    paulis_x, paulis_zz hcz, paulis_zz hby, paulis_zz hax, ifD, rv_ifte]
  cases ma <;> cases mb <;> cases mc <;> simp only [Matrix.mul_assoc, if_true, if_false,
    Bool.false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, rv_one,
    rv_zW, Idx.ma, Idx.mb, Idx.mc, Idx.sx, Idx.sy, Idx.sz]

/-- ★★ **One branch of the `|AutoCCZ>` template is `CCZ`**, as the channel builds it. -/
theorem autoK_eq {a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim}
    (hd : [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3].Nodup)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) :
    autoK a b c x y z p1 q1 p2 q2 p3 q3 ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 =
      autoW ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 •
        (cczP a b c * autoAnc x y z p1 q1 p2 q2 p3 q3 ma mb mc sx sy sz s1 s2 t1 t2 w1 w2) := by
  have hd9 : [x, y, z, p1, q1, p2, q2, p3, q3].Nodup := (List.drop_sublist 3 _).nodup hd
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd'
  obtain ⟨⟨hab, hac, hax, hay, haz, hap1, haq1, hap2, haq2, hap3, haq3⟩, ⟨hbc, hbx, hby, hbz, hbp1, hbq1, hbp2, hbq2, hbp3, hbq3⟩, ⟨hcx, hcy, hcz, hcp1, hcq1, hcp2, hcq2, hcp3, hcq3⟩, ⟨hxy, hxz, hxp1, hxq1, hxp2, hxq2, hxp3, hxq3⟩, ⟨hyz, hyp1, hyq1, hyp2, hyq2, hyp3, hyq3⟩, ⟨hzp1, hzq1, hzp2, hzq2, hzp3, hzq3⟩, ⟨hp1q1, hp1p2, hp1q2, hp1p3, hp1q3⟩, ⟨hq1p2, hq1q2, hq1p3, hq1q3⟩, ⟨hp2q2, hp2p3, hp2q3⟩, ⟨hq2p3, hq2q3⟩, hp3q3, -⟩ := hd'
  have nx : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  rw [autoK_rv (nx hcz) (nx hby) (nx hax) hxy hxz hyz]
  unfold autoKW
  rw [auto_prep hd9]
  simp only [Matrix.mul_smul]
  rw [auto_branch_ch hd ma mb mc sx sy sz s1 s2 t1 t2 w1 w2, smul_smul, rv_smul, rv_mul]
  unfold autoW autoAnc
  rw [show rv dim (ccz3 (zW a) (zW b) (zW c)) = cczP a b c by
    simp only [ccz3, cczP, rv_diag3, rv_zW]]

end FormalRV.QParamPPM.CczTeleport
