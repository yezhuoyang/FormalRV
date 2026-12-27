import FormalRV.Compile.Lowering.Resources.ResourceFrame

/-!
# Canonical surgery validity under a virtual call frame

This module proves that canonical surgery validity survives a virtual call frame (`valid`, `checked`,
`band_at`): the exact parent count, merged type declaration, preparation band, extraction workspace, split
yields and independent resource histories are transported together. The merged block name must not alias the
logical family, because its extraction address denotes the merged block, not a resource port.
-/

namespace FormalRV.Compile.FramedProtocol

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation ValidationTraversal
open ResourceFrame (environment)

theorem band_at (env : Environment) (frame : CallFrame) (family : String) (base : Nat)
    (b : Band) : (offsetBand base b).at (environment frame family env) =
      ResourceFrame.band base (b.at env) := rfl

theorem valid (env : Environment) (frame : CallFrame) (family : String) (p : Protocol)
    (code : CodeBlock) (decls : List (String × String × Nat))
    (name : p.merged.mname ≠ family) (checked : p.Valid code decls env) :
    (frame.protocol family p).Valid code decls (environment frame family env) := by
  rcases checked with ⟨hk, hd, hn, ht, ha, hm, hc, hr, he, hp, hb, hpr, hpb, hprd,
    hor, hob, hord, hs, hy, hcomm, hlog, hdata, hcheck, hout, hsyn, hanc, hrec, hsy⟩
  simp only [Protocol.Valid, CallFrame.protocol]
  refine ⟨hk, hd, ?_, ?_, congrArg (offsetBand frame.physical) ha,
    congrArg (offsetBand frame.physical) hm, congrArg (offsetBand frame.physical) hc,
    hr, ?_, ?_, ?_, hpr, ?_, hprd, hor, ?_, hord, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [CallFrame.target] using! hn
  · simpa [CallFrame.target] using! ht
  · simp [he, CallFrame.address, name]
  · simp [hp]
  · simpa [CallFrame.target] using! hb
  · simpa [hpr, CallFrame.classical] using! congrArg (offsetBand frame.syndrome) hpb
  · simpa [hor, CallFrame.classical] using! congrArg (offsetBand frame.record) hob
  · exact congrArg (frame.target family) hy
  · exact ResourceFrame.commuting env frame family p.target hcomm
  · exact (ResourceFrame.logical env frame family p.target code.k).mpr hlog
  · simpa [offsetBand, ResourceFrame.eval, Environment.eval, nexpr_eval,
      environment, Nat.add_assoc] using! congrArg (frame.physical + ·) hdata
  · simpa [offsetBand, ResourceFrame.eval, Environment.eval, nexpr_eval,
      environment, Nat.add_assoc] using! congrArg (frame.physical + ·) hcheck
  · simpa [offsetBand, ResourceFrame.eval, Environment.eval, nexpr_eval,
      environment, Nat.add_assoc] using! congrArg (frame.record + ·) hout
  · rw [ResourceFrame.parent_count]
    simpa [offsetBand, ResourceFrame.eval, Environment.eval, nexpr_eval,
      environment, Nat.add_assoc] using! congrArg (frame.syndrome + ·) hsyn
  · obtain ⟨pa, member, width, disj₁, disj₂, disj₃, fresh⟩ := hanc
    refine ⟨offsetBand frame.physical pa, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Option.mem_def] using! congrArg (Option.map (offsetBand frame.physical)) member
    · rw [ResourceFrame.parent_count]
      simpa [offsetBand, ResourceFrame.eval, Environment.eval, nexpr_eval,
        environment, Nat.add_assoc] using! congrArg (frame.physical + ·) width
    · exact (ResourceFrame.disjoint_band _ _ _).mpr disj₁
    · exact (ResourceFrame.disjoint_band _ _ _).mpr disj₂
    · exact (ResourceFrame.disjoint_band _ _ _).mpr disj₃
    · intro old present
      obtain ⟨previous, wasPresent, rfl⟩ := List.mem_map.mp present
      obtain ⟨dataFresh, checkFresh, parentFresh⟩ := fresh previous wasPresent
      exact ⟨(ResourceFrame.disjoint_band _ _ _).mpr dataFresh,
        (ResourceFrame.disjoint_band _ _ _).mpr checkFresh,
        (ResourceFrame.disjoint_band _ _ _).mpr parentFresh⟩
  · intro old present
    obtain ⟨previous, wasPresent, rfl⟩ := List.mem_map.mp present
    exact (ResourceFrame.disjoint_band _ _ _).mpr (hrec previous wasPresent)
  · intro old present
    obtain ⟨previous, wasPresent, rfl⟩ := List.mem_map.mp present
    exact (ResourceFrame.disjoint_band _ _ _).mpr (hsy previous wasPresent)

theorem checked (env : Environment) (frame : CallFrame) (family : String) (p : Protocol)
    (code : CodeBlock) (decls : List (String × String × Nat))
    (name : p.merged.mname ≠ family) (accepted : p.check code decls env = true) :
    (frame.protocol family p).check code decls (environment frame family env) = true :=
  (Protocol.check_iff _ _ _ _).mpr (valid env frame family p code decls name
    ((Protocol.check_iff _ _ _ _).mp accepted))

#verify_clean band_at
#verify_clean valid
#verify_clean checked

end FormalRV.Compile.FramedProtocol
