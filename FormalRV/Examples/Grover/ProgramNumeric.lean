import FormalRV.Examples.Grover.MCZModel
import FormalRV.QParamSpecPPM.Regions.HLoopRegion
import FormalRV.QParamSpecPPM.ScopedPackets.RecordedReadout

/-! Numerical physical layout of one complete Grover iteration and its enclosing
program. All loop counts remain symbolic parameters. -/
set_option autoImplicit false
namespace FormalRV.Examples.Grover.ProgramNumeric
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM

def width (n : Nat) : Nat := 6*n+2*MCZModel.width n
noncomputable def readout (dim n rec M : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C i => Com.useq C
    (RecordedReadout.command dim i M (rec+n+i))) Com.cskip
noncomputable def iterate (dim n s anc AB MB M : Nat) : BaseCom dim :=
  Com.useq (maskCom dim s n)
    (Com.useq (MCZModel.command dim n anc AB MB M)
      (Com.useq (maskCom dim s n)
        (Com.useq (HLoopRegion.command dim n 0
          (AB+MCZModel.width n) (MB+3*MCZModel.width n) M)
          (Com.useq (xBandCom dim n)
            (Com.useq (MCZModel.command dim n anc
              (AB+MCZModel.width n+3*n) (MB+3*MCZModel.width n+9*n) M)
              (Com.useq (xBandCom dim n)
                (HLoopRegion.command dim n 0
                  (AB+2*MCZModel.width n+3*n) (MB+6*MCZModel.width n+9*n) M)))))))
noncomputable def command (dim n k s anc rec AB MB M : Nat) : BaseCom dim :=
  Com.useq (HLoopRegion.command dim n 0 AB MB M)
    (Com.useq ((List.range k).foldl (fun C r => Com.useq C
      (iterate dim n s anc (AB+3*n+r*width n) (MB+9*n+3*(r*width n)) M)) Com.cskip)
      (readout dim n rec M))

theorem width_eq (n : Nat) : width n=6*n+84*(n-3)+96 := by
  simp only [width,MCZModel.width]
  omega
end FormalRV.Examples.Grover.ProgramNumeric
