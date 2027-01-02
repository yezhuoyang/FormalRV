(* C2, family merges and cat checks, as emitted.

   The certificate of a family merge (`Merge_templates`) is built at one member.  Here the statements P2 emits for
   the merge itself (the rounds with their family loops, the cat preparation and reads, the decode and parities of
   the tail) are simulated at small instances (`Family_instances`).  At each instance the emitted circuit must
   measure the product of the fixed factors and of the members whose mask is 1, with the declared outcome.  Larger
   families follow by the uniformity of the template (the doubling layers of the cat and the per-member ladders),
   which is the part this check does not cover. *)

open Gexpr
open Sysc_ir
module T = Sysc_stab
open Fragment_simulation
open Merge_templates

(* the instances simulated with members sharing a block *)
let shared_instances = ref 0

(* An instance ready to simulate: the fragment, the keys of its last check pair's records, and the observable
   whose outcome is the parity of that pair *)
type job = {
  what : string;
  plan : plan;
  last_pair : (string, exn) result * (string, exn) result;
  observable : (string * Code.pauli) list;
  negative : bool;
  shared : bool;
}

(* None: the declared product is not Hermitian at the instance, so the merge is not defined there. *)
let prepare_instance (f : Emitted_family.t) (i : Family_instances.t) : job option =
  let c = f.c in
  (* every other variable at a value of its own, so that unrelated addresses differ *)
  let others = List.mapi (fun i v -> (v, 1000 * (i + 1))) f.others in
  let names = { i.names with assigned = i.names.assigned @ others } in
  let scope = Instance_names.scope names in
  let helper = Instance_names.close_qubit names scope c.mc_helper in
  let guards = Hashtbl.create 4 in
  let split = (Meas (Sys_ast.BZ, helper, BI ("split", Lit 0, Lit 1)), []) in
  let operations = Instance_statements.operations names guards scope f.emitted @ [ split ] in
  let present = Family_product.present f names scope i in
  let observable, phase = Family_product.declared f names scope present in
  if phase mod 2 <> 0 then None
  else
    let ports = Hashtbl.create 64 in
    let note_port = function
      | (QG _ as q), _ -> Hashtbl.replace ports (Family_product.key names scope q) ()
      | _ -> ()
    in
    List.iter (fun (x : Emitted_family.fixed) -> List.iter note_port x.sites) f.fixed;
    let is_data key = String.starts_with ~prefix:"d:" key || Hashtbl.mem ports key in
    let plan =
      prepare ~key:raw_key ~is_data ~plus:[ helper ] ~source:(Family_product.source names)
        ~guards:(fun id -> snd (Hashtbl.find guards id))
        ~negated:(fun id -> fst (Hashtbl.find guards id))
        ~recycle:true operations
    in
    let round, outcomes = c.mc_parity and last = c.mc_rounds - 1 in
    (* a key that does not evaluate fails where its read did *)
    let record j =
      try
        let scope = Instance_names.bind round last scope in
        let cell = Instance_names.close names scope (Add (outcomes, Lit ((2 * last) + j))) in
        Ok ("c:" ^ Polynomial_forms.canon_key cell)
      with e -> Error e
    in
    let mask = String.concat "" (List.map (fun is -> if is then "1" else "0") present) in
    let what = Printf.sprintf "%s family merge as emitted (%d members, mask %s)" c.mc_unit i.size mask in
    let shared = List.exists2 ( <> ) (List.init i.size Fun.id) i.partition in
    Some { what; plan; last_pair = (record 0, record 1); observable; negative = phase mod 4 = 2; shared }

(* The simulated fragment measures the declared product. *)
let check_job job =
  let sim = run job.plan in
  let outcome = function
    | Error e -> raise e
    | Ok key -> (
        match Hashtbl.find_opt sim.outs key with
        | Some o -> o
        | None -> mismatch "%s: the last check pair is not written" job.what)
  in
  let parity = T.axor (outcome (fst job.last_pair)) (outcome (snd job.last_pair)) in
  if job.observable <> [] then against ~what:job.what sim job.observable job.negative parity
  else if parity <> T.aconst job.negative then
    mismatch "%s: the product is the identity but the outcome is not constant" job.what

type prepared =
  | Job of job
  | Unevaluated
    (* an index does not evaluate (a power of two at a sampled exponent, a product past the machine integer) *)
  | Failed of exn

(* Every instance is prepared in order (its names are evaluated: Sysc_lin and Gexpr share memo tables).  The first
   that fails ends the preparation, as it ends the check. *)
let rec prepare_all f = function
  | [] -> []
  | i :: rest -> (
      match prepare_instance f i with
      | Some job -> Job job :: prepare_all f rest
      | None -> prepare_all f rest
      | exception Gexpr.Refused _ -> Unevaluated :: prepare_all f rest
      | exception e -> [ Failed e ])

(* The number of instances checked.  The simulations and comparisons run in parallel (Work_pool) and are read in
   order. *)
let simulate_family (f : Emitted_family.t) : int =
  let oblige fmt = Printf.ksprintf (fun line -> obligations := line :: !obligations) fmt in
  let started = Unix.gettimeofday () in
  let chosen = Family_instances.choose f in
  if chosen = [] then
    oblige "%s: no instance of the family merge was found to simulate (%d shape variables)" f.c.mc_unit
      (List.length f.shape);
  let prepared = prepare_all f chosen in
  let results = Work_pool.map_results (function Job job -> check_job job | _ -> ()) prepared in
  let checked = ref 0 and unevaluated = ref 0 in
  let count item result =
    match (item, result) with
    | Unevaluated, _ | Job _, Error (Gexpr.Refused _) -> incr unevaluated
    | Failed e, _ | Job _, Error e -> raise e
    | Job job, Ok () ->
        incr checked;
        if job.shared then incr shared_instances
  in
  List.iter2 count prepared results;
  if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
    Printf.eprintf "[sysc]     family %s: %d instances simulated in %.1f s\n%!" f.c.mc_unit !checked
      (Unix.gettimeofday () -. started);
  if !checked = 0 && !unevaluated > 0 then
    oblige
      "%s: none of the %d chosen instances of the family merge could be evaluated (an index past the machine \
       integer at the sampled values)"
      f.c.mc_unit !unevaluated;
  !checked

(* The family simulated is the merge's own, or the same emission at its first members (`cat-labels`, `mc_sim`):
   the whole emission is then read gate by gate. *)
let family_instances (code : Code.block) (c : Expand_env.merge_cert) : int =
  match c.mc_fan with
  | Some whole when not (Expand_operands.is_port whole.ffactor) ->
      let fn, emitted = Option.value c.mc_sim ~default:(whole, c.mc_emitted) in
      if fn != whole then Family_contacts.check code c whole;
      simulate_family (Emitted_family.make code c fn emitted)
  | _ -> 0

let reset () = shared_instances := 0
