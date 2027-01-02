(* The facts in force while a unit is scheduled: its precondition's clauses, where its invented frames lie, and the
   ranges of the loops around the statement at hand. *)

open Gexpr

(* Each unit's frame facts (invented band, `.qec` band, extent), set by the driver from the record extents: its invented
   syndrome and record frames lie above its `.qec` frames' extents (Sysc_alloc places the program's invented frames
   after the `.qec` extents, and every call passes a callee frames inside its caller's), so an invented band never meets
   a `.qec` band. *)
let frame_facts : (string, (string * string * idx) list) Hashtbl.t = Hashtbl.create 64

(* Those of the unit being scheduled *)
let current_frames : (string * string * idx) list ref = ref []

(* ... as linear forms, derived again whenever more facts come into force (a loop's range, a pipelined trip's existence):
   a monus in an extent, `78624 * (n - 1)`, is linear only once the facts show that it does not truncate. *)
let frames_now () : Linear_facts.form list =
  List.map
    (fun (invented, qec, extent) ->
      Linear_facts.fsub
        (Linear_bounds.form_of (Var invented))
        (Linear_facts.fadd (Linear_bounds.form_of (Var qec)) (Linear_bounds.form_of extent)))
    !current_frames

(* The loop indices in scope: the terms a quantified clause is instantiated at *)
let binders_in_scope : idx list ref = ref []

(* `reuse-instances` (off unless named): an instance of a quantified or conditional clause is derived once on the way in,
   in the outermost scope where its bounds and premise are proved; the scopes inside keep its facts (they are in force
   there) and do not derive it again under their richer facts.  Sound (each fact is the clause at a valid assignment); a
   form it would linearize further inside stays the outer one.  Without it Pinnacle's pnReverseStep (74 clauses) derives
   every instance again at every nested scope: most of its 3 hours of scheduling. *)
let reuse_instances = ref false

(* the instances derived in the scopes around *)
let instantiated : (int * idx list, unit) Hashtbl.t = Hashtbl.create 64

(* Start unit [name], in no loop *)
let enter (name : string) : unit =
  (Conditional_facts.quantified :=
     match Hashtbl.find_opt Expand_env.unit_requires name with
     | Some requires -> Conditional_facts.quantified_of requires
     | None -> []);
  binders_in_scope := [];
  Hashtbl.reset instantiated;
  current_frames := Option.value ~default:[] (Hashtbl.find_opt frame_facts name)

(* [k] under the facts [ge] and the loop indices [terms]: first [ge], then the frame facts derived under them ([frames]),
   then the unit's quantified clauses at the indices in scope *)
let with_more_facts ?(frames = true) ?(terms = []) (ge : Linear_facts.form list) (k : unit -> 'a) : 'a =
  let saved = !binders_in_scope and added = ref [] in
  binders_in_scope := terms @ saved;
  Fun.protect ~finally:(fun () ->
      binders_in_scope := saved;
      List.iter (Hashtbl.remove instantiated) !added)
  @@ fun () ->
  Linear_bounds.with_facts ~ge @@ fun () ->
  Linear_bounds.with_facts ~ge:(if frames then frames_now () else []) @@ fun () ->
  let note key =
    if not (Hashtbl.mem instantiated key) then begin
      Hashtbl.replace instantiated key ();
      added := key :: !added
    end
  in
  let ge, ne =
    if !Conditional_facts.quantified = [] then ([], [])
    else if !reuse_instances then
      Conditional_facts.instances ~seen:(Hashtbl.mem instantiated) ~note !binders_in_scope
    else Conditional_facts.instances !binders_in_scope
  in
  Linear_bounds.with_facts ~ge ~ne k

let reset () =
  reuse_instances := false;
  Hashtbl.reset instantiated;
  Hashtbl.reset frame_facts;
  current_frames := [];
  binders_in_scope := []
