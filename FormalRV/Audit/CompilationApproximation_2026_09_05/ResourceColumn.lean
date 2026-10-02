import FormalRV.QParamSpecPPM.ResourceColumn

open FormalRV.QParamSpecPPM.ResourceColumn

namespace FormalRV.Audit.ResourceColumnControls

def fields : List (String × String) :=
  [("meas", "2*n"), ("frame", "n"), ("magicT", "0"), ("synthEps", "0"),
   ("bound", "upper"), ("ancilla", "n"), ("record", "3*n"), ("parity", "1"),
   ("embedding", "5*n+1")]
def accepted (fs : List (String × String)) : Bool :=
  match parseFields {} fs with | .ok _ => true | .error _ => false

-- These exercise the actual string parser, independently of reflected example columns.
#guard accepted fields
#guard !accepted (fields ++ [("frame", "0")])
#guard !accepted (fields ++ [("discarded", "0")])
#guard !accepted (fields.filter (fun f => f.1 != "frame"))
#guard !accepted (fields.filter (fun f => f.1 != "synthEps"))
#guard !accepted (fields.filter (fun f => f.1 != "embedding"))
#guard !accepted (fields.map (fun f => if f.1 == "bound" then (f.1, "probably") else f))
#guard !accepted (fields.map (fun f => if f.1 == "record" then (f.1, "n+") else f))

end FormalRV.Audit.ResourceColumnControls
