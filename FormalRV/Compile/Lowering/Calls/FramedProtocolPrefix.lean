import FormalRV.Compile.Lowering.Calls.FramedProtocol
import FormalRV.Compile.Source.SourceResourceFrame

/-!
# Freshness of framed callee resources against the caller history

This module proves that a callee's translated resources remain fresh against an unshifted caller
history. `Below` states that earlier caller bands end at or below the three corresponding call
bases, and only the callee's local history is translated (`environment`); caller bands are neither
discarded nor shifted a second time. `disjoint_prior`, `valid`, `checked`, `final_pair` and
`measurement` carry this through surgery validity and measurement.
-/

namespace FormalRV.Compile.FramedProtocolPrefix

open FormalRV.QParamQEC.Syntax
open TranslationValidation ValidationTraversal

def environment (frame : CallFrame) (family : String) (localEnv caller : Environment) :
    Environment :=
  { ResourceFrame.environment frame family localEnv with
    usedAncilla := caller.usedAncilla ++
      localEnv.usedAncilla.map (ResourceFrame.band frame.physical)
    usedRecord := caller.usedRecord ++ localEnv.usedRecord.map (ResourceFrame.band frame.record)
    usedSyndrome := caller.usedSyndrome ++
      localEnv.usedSyndrome.map (ResourceFrame.band frame.syndrome) }

structure Below (frame : CallFrame) (caller : Environment) : Prop where
  physical : ∀ b ∈ caller.usedAncilla, b.2 ≤ frame.physical
  record : ∀ b ∈ caller.usedRecord, b.2 ≤ frame.record
  syndrome : ∀ b ∈ caller.usedSyndrome, b.2 ≤ frame.syndrome

theorem disjoint_prior (base : Nat) (localBand old : Nat × Nat) (below : old.2 ≤ base) :
    disjoint (ResourceFrame.band base localBand) old :=
  Or.inr (below.trans (Nat.le_add_right _ _))

theorem valid (env caller : Environment) (frame : CallFrame) (family : String) (p : Protocol)
    (code : CodeBlock) (decls : List (String × String × Nat))
    (name : p.merged.mname ≠ family) (checked : p.Valid code decls env)
    (below : Below frame caller) :
    (frame.protocol family p).Valid code decls (environment frame family env caller) := by
  have moved := FramedProtocol.valid env frame family p code decls name checked
  rcases moved with ⟨hk, hd, hn, ht, ha, hm, hc, hr, he, hp, hb, hpr, hpb, hprd,
    hor, hob, hord, hs, hy, hcomm, hlog, hdata, hcheck, hout, hsyn, hanc, hrec, hsy⟩
  refine ⟨hk, hd, hn, ht, ha, hm, hc, hr, he, hp, hb, hpr, hpb, hprd,
    hor, hob, hord, hs, hy, hcomm, hlog, hdata, hcheck, hout, hsyn, ?_, ?_, ?_⟩
  · obtain ⟨pa, member, width, disj₁, disj₂, disj₃, fresh⟩ := hanc
    obtain ⟨raw, wasMember, rfl⟩ := Option.mem_map.mp member
    refine ⟨_, member, width, disj₁, disj₂, disj₃, ?_⟩
    intro old present
    rcases List.mem_append.mp present with prior | localPresent
    · exact ⟨disjoint_prior frame.physical (p.allocatedData.at env) old (below.physical old prior),
        disjoint_prior frame.physical (p.allocatedChecks.at env) old (below.physical old prior),
        disjoint_prior frame.physical (raw.at env) old (below.physical old prior)⟩
    · exact fresh old localPresent
  · intro old present
    rcases List.mem_append.mp present with prior | localPresent
    · exact disjoint_prior frame.record (p.merged.mout.at env) old (below.record old prior)
    · exact hrec old localPresent
  · intro old present
    rcases List.mem_append.mp present with prior | localPresent
    · exact disjoint_prior frame.syndrome (p.extraction.edst.at env) old (below.syndrome old prior)
    · exact hsy old localPresent

theorem checked (env caller : Environment) (frame : CallFrame) (family : String) (p : Protocol)
    (code : CodeBlock) (decls : List (String × String × Nat))
    (name : p.merged.mname ≠ family) (accepted : p.check code decls env = true)
    (below : Below frame caller) :
    (frame.protocol family p).check code decls (environment frame family env caller) = true :=
  (Protocol.check_iff _ _ _ _).mpr (valid env caller frame family p code decls name
    ((Protocol.check_iff _ _ _ _).mp accepted) below)

theorem final_pair (env caller : Environment) (frame : CallFrame) (family : String)
    (p : Protocol) (code : CodeBlock) (decls : List (String × String × Nat))
    (checked : p.Valid code decls env) :
    ExecutionMatch.finalPair (environment frame family env caller) (frame.protocol family p) =
      ResourceFrame.band frame.record (ExecutionMatch.finalPair env p) := by
  have positive := checked.2.1
  have width := checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change env.eval p.merged.mout.hi = env.eval p.merged.mout.lo + 2 * code.d at width
  change (frame.record + env.eval p.merged.mout.hi - 2,
    frame.record + env.eval p.merged.mout.hi) =
      (frame.record + (env.eval p.merged.mout.hi - 2), frame.record + env.eval p.merged.mout.hi)
  congr 1
  omega

theorem measurement (env caller : Environment) (frame : CallFrame) (family : String)
    (p : Protocol) (code : CodeBlock) (decls : List (String × String × Nat))
    (a : ExecutionMatch.Addressing) (ctx : FormalRV.QParamPPM.Instrument.Context)
    (fs : List FormalRV.QParamPPM.PFactorS) (destination : FormalRV.QParamPPM.CSite)
    (records : ExecutionSimulation.Records) (name : p.merged.mname ≠ family)
    (dataName : a.dataFamily ≠ family) (accepted : p.check code decls env = true)
    (below : Below frame caller)
    (ceiling : ∀ pair ∈ records.used, pair.2 ≤ frame.record)
    (matched : ExecutionMatch.groundSource code a ctx fs = some (groundTarget env p.target)) :
    let moved := frame.protocol family p
    let localEnv := environment frame family env caller
    ExecutionMatch.Atom code decls (SourceResourceFrame.addressing frame family a) records
      (.leaf ctx (.measP fs destination)) (.measurement localEnv moved)
      (records.bind destination.reg (ctx.index destination.idx)
        (ExecutionMatch.finalPair localEnv moved)) := by
  apply ExecutionMatch.Atom.measP (checked env caller frame family p code decls name accepted below)
  · exact SourceResourceFrame.matching code a ctx env frame family fs p.target dataName matched
  · intro member
    have bound := ceiling _ member
    have valid := (Protocol.check_iff _ _ _ _).mp accepted
    have positive := valid.2.1
    have width := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    change env.eval p.merged.mout.hi = env.eval p.merged.mout.lo + 2 * code.d at width
    change frame.record + env.eval p.merged.mout.hi ≤ frame.record at bound
    omega

#verify_clean disjoint_prior
#verify_clean valid
#verify_clean checked
#verify_clean final_pair
#verify_clean measurement

end FormalRV.Compile.FramedProtocolPrefix
