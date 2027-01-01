(* The instances a parameter point calls (`derive-contracts`, C1.2): each unit's formals over its calls.
   A maintenance contract's round is a call of its helper at zero arguments. *)

open Sysc_ir

type t = { boxes : Sysc_box.t option; rounds : (string, Sysc_box.env) Hashtbl.t }
(* the round helpers compiled only for a maintenance contract *)

let compute (job : Compile_job.t) (units : unit_ list) : t =
  let boxes =
    if not job.Compile_job.derive then None
    else
      Some
        (Stage_trace.timed "C1 instance boxes" (fun () ->
             Sysc_box.compute ~params:(Option.get !Parameter_point.point)
               ~roots:(Compile_job.maintenance_roots job) units))
  in
  { boxes; rounds = Hashtbl.create 4 }

let reached (b : t) (name : string) : bool =
  Hashtbl.mem b.rounds name || match b.boxes with Some x -> Sysc_box.reached x name | None -> false

let env (b : t) (name : string) : Sysc_box.env =
  match (b.boxes, Hashtbl.find_opt b.rounds name) with
  | _, Some e -> e
  | Some b, None -> Sysc_box.env_of b name
  | None, None -> []

(* one environment per called instance, where the instances are kept (Sysc_box) *)
let envs (b : t) (name : string) : Sysc_box.env list =
  match (b.boxes, Hashtbl.find_opt b.rounds name) with
  | _, Some e -> [ e ]
  | Some b, None -> Sysc_box.envs_of b name
  | None, None -> [ [] ]
