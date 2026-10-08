(* Source write effects, independent of lowering/export metadata. The finite search is
   checked before use; its fallback permits every write. EffectInference.lean proves
   the corresponding reference inference sound at every finite call depth. *)
open Qppm_ast

type flags = { ports : bool; c : bool; m : bool }
type table = (string * flags) list

let empty = { ports = false; c = false; m = false }
let top = { ports = true; c = true; m = true }
let join a b = { ports = a.ports || b.ports; c = a.c || b.c; m = a.m || b.m }
let covers large small =
  (not small.ports || large.ports) && (not small.c || large.c) && (not small.m || large.m)
let lookup table name = match List.assoc_opt name table with Some e -> e | None -> top

let rec body calls = function
  | PrepMagic _ -> { empty with ports = true }
  | Meas _ -> { empty with c = true }
  | MeasP (_, site) | ParityC (_, _, _, _, site) -> { empty with c = site.creg = C; m = site.creg = M }
  | App (a,b) | Ite (_,a,b) -> join (body calls a) (body calls b)
  | ForRange (_,_,_,b) | ForRangeH (_,_,_,b) | ForRangeDown (_,_,b)
  | Embed (_,b) | Cond (_,b) | CondNot (_,b) -> body calls b
  | Call (name,_,_) -> calls name
  | Nop | Gate _ | Rot _ | FrameP _ | FrameC _ | PpmRot _ -> empty

let check gadgets table = List.for_all (fun (g : gadget) ->
  covers (lookup table g.gname) (body (lookup table) g.gbody)) gadgets

let step gadgets table = List.map (fun (g : gadget) ->
  (g.gname, body (lookup table) g.gbody)) gadgets

let rec iterate gadgets budget table =
  if budget <= 0 then table else iterate gadgets (budget - 1) (step gadgets table)

let infer_with gadgets budget =
  let initial = List.map (fun (g : gadget) -> (g.gname, empty)) gadgets in
  let candidate = iterate gadgets budget initial in
  if check gadgets candidate then candidate else []

let infer gadgets = infer_with gadgets (3 * List.length gadgets + 1)
