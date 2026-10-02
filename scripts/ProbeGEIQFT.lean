import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Summary.ResourceProof

open FormalRV.Audit.GidneyEkera2021.ResourceProof
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

#eval (GadgetEnv.find geGadgets "mulInPlaceConst").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "mulAccConst").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "ctrlAddConst").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "cPrepMasked").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "cPrepConst").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "addConstInto").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "cxCascade").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "accYSwapG").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "cosetPrepFromZero").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "gIdealIQFT").map (fun d => (d.params, toString (repr d.body)))
#eval (GadgetEnv.find geGadgets "gIdealIQFTRead").map (fun d => (d.params, toString (repr d.body)))
