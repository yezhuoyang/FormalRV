import FormalRV.Examples.Grover.OuterAllocated
import FormalRV.Examples.Grover.CCXAllocated
import FormalRV.Examples.Grover.CZOccurrences
import FormalRV.QParamSpecPPM.Allocator.ScopedInterpretation

/-! Whole-program allocation of the actual scoped Grover artifact. Nested chain loops,
both parameter branches, and every evolving record map are passed through the existing
allocator. The only leaves are the checked named H, compact CCX, CZ, frame and readout
implementations; successful whole-program interpretation is a conclusion. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.Grover.ProgramAllocated

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Examples.Grover.OuterAllocated FormalRV.Examples.Grover.ProgramLayout
open FormalRV.Examples.Grover.CZLayout

def ccxAfter (cfg : Placement) (st : Cursor) (d : Bool) (w : Fin 4) : Cursor :=
  CCXAllocated.after cfg st (CCXLayout.record d w)
noncomputable def ccxCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (d : Bool) (w : Fin 4) : BaseCom dim :=
  CCXCompact.command cfg st env ae dim (CCXLayout.firstSite d w)
    (CCXLayout.controlA w) (CCXLayout.controlB w) (CCXLayout.target w)

def chainBefore (st : Cursor) (d : Bool) (w : Fin 4) : Cursor :=
  loopBefore st "j" (.lit 1) (CCXLayout.block d w)
def chainAfter (st : Cursor) (d : Bool) (w : Fin 4) : Cursor :=
  loopAfter st (.lit 1) (.sub (.var "n") (.lit 2)) (CCXLayout.block d w)
noncomputable def chainCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (d : Bool) (w : Fin 4) : BaseCom dim :=
  (List.range (nval env ae-2-1)).foldl (fun C j => Com.useq C
    (ccxCommand cfg (chainBefore st d w) ae dim (("j",1+j)::env) d w)) Com.cskip

theorem chain_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (d : Bool) (w : Fin 4) :
    AllocatedAs cfg st (chainAfter st d w) ae dim env
      (.forRange "j" (.lit 1) (.sub (.var "n") (.lit 2)) (CCXLayout.block d w))
      (chainCommand cfg st ae dim env d w) := by
  apply AllocatedAs.forRange_uniform (bodyAfter := ccxAfter cfg (chainBefore st d w) d w)
  case hfree => cases d <;> fin_cases w <;> decide
  intro j
  exact CCXAllocated.artifact_allocated cfg (chainBefore st d w) ae dim (("j",1+j)::env) d w

def czAfter (cfg : Placement) (st : Cursor) : Cursor :=
  NamedCXAllocation.after cfg st (.lit 0) (.lit 1) (.lit 2) (.lit 3) (.lit 4) (.lit 5)
noncomputable def czCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (d central : Bool) : BaseCom dim :=
  CZCompiled.threeCommand cfg st env ae dim (CZOccurrences.site d central 0)
    (CZOccurrences.a central) (CZOccurrences.b central)

def afterHead (cfg : Placement) (st : Cursor) (d : Bool) : Cursor := ccxAfter cfg st d 0
def afterForward (cfg : Placement) (st : Cursor) (d : Bool) : Cursor :=
  chainAfter (afterHead cfg st d) d 1
def afterCentral (cfg : Placement) (st : Cursor) (d : Bool) : Cursor :=
  czAfter cfg (afterForward cfg st d)
def afterReverse (cfg : Placement) (st : Cursor) (d : Bool) : Cursor :=
  chainAfter (afterCentral cfg st d) d 2
def afterLarge (cfg : Placement) (st : Cursor) (d : Bool) : Cursor :=
  ccxAfter cfg (afterReverse cfg st d) d 3

noncomputable def largeCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (d : Bool) : BaseCom dim :=
  Com.useq (ccxCommand cfg st ae dim env d 0)
    (Com.useq (chainCommand cfg (afterHead cfg st d) ae dim env d 1)
      (Com.useq (czCommand cfg (afterForward cfg st d) ae dim env d true)
        (Com.useq (chainCommand cfg (afterCentral cfg st d) ae dim env d 2)
          (ccxCommand cfg (afterReverse cfg st d) ae dim env d 3))))

theorem large_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (d : Bool) :
    AllocatedAs cfg st (afterLarge cfg st d) ae dim env (CCXLayout.large d)
      (largeCommand cfg st ae dim env d) := by
  have h0 := CCXAllocated.artifact_allocated cfg st ae dim env d 0
  have h1 := chain_allocated cfg (afterHead cfg st d) ae dim env d 1
  rw [← CCXLayout.forward_shape] at h1
  have h2 := CZOccurrences.allocated cfg (afterForward cfg st d) ae dim env d true
  have h3 := chain_allocated cfg (afterCentral cfg st d) ae dim env d 2
  rw [← CCXLayout.reverse_shape] at h3
  have h4 := CCXAllocated.artifact_allocated cfg (afterReverse cfg st d) ae dim env d 3
  have h34 := h3.to_appPieces.seqAll_append _ _ h4.to_appPieces
  have h234 := h2.to_appPieces.seqAll_append _ _ h34
  have h1234 := h1.to_appPieces.seqAll_append _ _ h234
  have hall := h0.to_appPieces.seqAll_append _ _ h1234
  have hfp : pieces (CCXLayout.forward d) = [CCXLayout.forward d] := by
    rw [CCXLayout.forward_shape]; rfl
  have hrp : pieces (CCXLayout.reverse d) = [CCXLayout.reverse d] := by
    rw [CCXLayout.reverse_shape]; rfl
  apply AllocatedAs.of_appPieces
  rw [CCXLayout.appPieces_eq, CCXLayout.large_shape]
  simpa only [CCXLayout.appPieces_eq, CCXLayout.block, CZOccurrences.block,
    Bool.true_eq, ↓reduceIte, Fin.reduceFinMk,
    hfp, hrp, List.singleton_append, List.append_assoc] using hall

def beforeSmall (cfg : Placement) (st : Cursor) (d : Bool) : Cursor :=
  ⟨(afterLarge cfg st d).base, st.cmap⟩
def mczAfter (cfg : Placement) (st : Cursor) (d : Bool) : Cursor :=
  ⟨(czAfter cfg (beforeSmall cfg st d)).base, st.cmap⟩
noncomputable def mczCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (d : Bool) : BaseCom dim :=
  if (GPred.nonzero (.sub (.var "n") (.lit 2))).eval env ae then
    largeCommand cfg st ae dim env d
  else czCommand cfg (beforeSmall cfg st d) ae dim env d false

theorem mcz_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (d : Bool) :
    AllocatedAs cfg st (mczAfter cfg st d) ae dim env (CCXLayout.mcz d)
      (mczCommand cfg st ae dim env d) := by
  rw [CCXLayout.mcz_shape]
  exact AllocatedAs.ite _ (large_allocated cfg st ae dim env d)
    (CZOccurrences.allocated cfg (beforeSmall cfg st d) ae dim env d false)

def afterX0 (st : Cursor) := xAfter st 0
def afterOracle (cfg : Placement) (st : Cursor) := mczAfter cfg (afterX0 st) false
def afterX1 (cfg : Placement) (st : Cursor) := xAfter (afterOracle cfg st) 1
def afterH1 (cfg : Placement) (st : Cursor) := hAfter (afterX1 cfg st) 1
def afterX2 (cfg : Placement) (st : Cursor) := xAfter (afterH1 cfg st) 2
def afterDiffuser (cfg : Placement) (st : Cursor) := mczAfter cfg (afterX2 cfg st) true
def afterX3 (cfg : Placement) (st : Cursor) := xAfter (afterDiffuser cfg st) 3
def iterateAfter (cfg : Placement) (st : Cursor) := hAfter (afterX3 cfg st) 2

noncomputable def iterateCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : BaseCom dim :=
  Com.useq (xCommand cfg ae dim env 0)
    (Com.useq (mczCommand cfg (afterX0 st) ae dim env false)
      (Com.useq (xCommand cfg ae dim env 1)
        (Com.useq (hCommand cfg (afterX1 cfg st) ae dim env 1)
          (Com.useq (xCommand cfg ae dim env 2)
            (Com.useq (mczCommand cfg (afterX2 cfg st) ae dim env true)
              (Com.useq (xCommand cfg ae dim env 3)
                (hCommand cfg (afterX3 cfg st) ae dim env 2)))))))

theorem iterate_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : AllocatedAs cfg st (iterateAfter cfg st) ae dim env iterate
      (iterateCommand cfg st ae dim env) := by
  have h0 := x_allocated cfg st ae dim env 0
  have h1 := mcz_allocated cfg (afterX0 st) ae dim env false
  have h2 := x_allocated cfg (afterOracle cfg st) ae dim env 1
  have h3 := h_allocated cfg (afterX1 cfg st) ae dim env 1
  have h4 := x_allocated cfg (afterH1 cfg st) ae dim env 2
  have h5 := mcz_allocated cfg (afterX2 cfg st) ae dim env true
  have h6 := x_allocated cfg (afterDiffuser cfg st) ae dim env 3
  have h7 := h_allocated cfg (afterX3 cfg st) ae dim env 2
  apply AllocatedAs.of_appPieces
  rw [CCXLayout.appPieces_eq, ProgramLayout.iterate_shape]
  exact h0.app (h1.app (h2.app (h3.app (h4.app (h5.app (h6.app h7))))))

def iterateBefore (st : Cursor) : Cursor := loopBefore st "r" (.lit 0) iterate
def iterationsAfter (st : Cursor) : Cursor := loopAfter st (.lit 0) (.var "k") iterate
noncomputable def iterationsCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : BaseCom dim :=
  (List.range ((GExpr.var "k").eval env ae)).foldl (fun C r => Com.useq C
    (iterateCommand cfg (iterateBefore st) ae dim (("r",r)::env))) Com.cskip

theorem iterations_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : AllocatedAs cfg st (iterationsAfter st) ae dim env loop
      (iterationsCommand cfg st ae dim env) := by
  rw [loop_shape]
  apply AllocatedAs.forRange_uniform (bodyAfter := iterateAfter cfg (iterateBefore st))
  case hfree => decide
  intro r
  simpa only [nexpr_eval, Nat.zero_add] using
    iterate_allocated cfg (iterateBefore st) ae dim (("r",r)::env)

def afterFirst := hAfter start 0
def afterIterations := iterationsAfter afterFirst
def afterProgram := layerAfter afterIterations readoutCell
noncomputable def command (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) : BaseCom dim :=
  let cfg := placement AB MB M
  Com.useq (hCommand cfg start ae dim env 0)
    (Com.useq (iterationsCommand cfg afterFirst ae dim env)
      (readoutCommand cfg ae dim env))

theorem allocated (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    AllocatedAs (placement AB MB M) start afterProgram ae dim env ScopedArtifact.body
      (command env ae dim AB MB M) := by
  rw [program_shape]
  exact (h_allocated _ start ae dim env 0).app
    ((iterations_allocated _ afterFirst ae dim env).app
      (readout_allocated _ afterIterations ae dim env))

theorem denotes (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denoteExact ScopedArtifact.body.file.gadgets 1024 ae dim
        (.lit AB) (.lit MB) (.lit M) env ScopedArtifact.body.file.prog = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval (command env ae dim AB MB M) ρ := by
  apply ScopedInterpretation.RealizesExact.denote
  exact ScopedInterpretation.RealizesExact.of_allocated ScopedArtifact.compilation_pin
    (allocated env ae dim AB MB M)

#verify_clean chain_allocated
#verify_clean large_allocated
#verify_clean mcz_allocated
#verify_clean iterate_allocated
#verify_clean iterations_allocated
#verify_clean allocated
#verify_clean denotes

end FormalRV.Examples.Grover.ProgramAllocated
