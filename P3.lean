import FormalRV.Audit.GidneyEkera2021.ResourceProof
open FormalRV.Audit.GidneyEkera2021.ResourceProof
-- ALL admissible inverse pairs at bits=3 (the shipped witness width)
#eval (List.range 8).filterMap (fun c => if c*c % 8 == 1 then some (c, mulInPlaceCliffN 3 c c) else none)
-- ...and at bits=4, where genuine non-self-inverse pairs exist
#eval ((List.range 16).flatMap (fun c => (List.range 16).filterMap (fun d =>
  if c*d % 16 == 1 then some ((c,d), mulInPlaceCliffN 4 c d) else none)))
