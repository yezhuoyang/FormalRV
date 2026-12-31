(* The declared-step loops whose trips run one after another, as the span check proves them. *)

open Gexpr
module S = Sys_ast

(* `empty-ranges` (off unless named; Sysc.compile_once): C6 reads a loop by its trip count: one
   from a maximum to a minimum that share an arm runs no trip (`never_runs`), and one of one trip at
   most is its body at its only index (C6 spans and C6 trips) *)
let empty_ranges = ref false

(* The proofs of the span check (C6 spans, which runs first): every trip ends by B + its step (the
   fit) and every operation of a trip starts at or after B.  Trip v occupies [B + C(v), B + C(v + 1))
   then, C the steps summed (Lean Spans.clock_prefix).  Keyed by the unit, the binder and the printed
   step, and counted: two loops of one unit may share binder and step (a peeled trip and the loop it
   was peeled from, two arms of a dispatch), and the proof of one says nothing of the other.  C6 trips
   takes a loop as serial by fit only when every loop of its unit with that binder and step has its
   proof (`all_fit`). *)
let fits : (string * string * string, int) Hashtbl.t = Hashtbl.create 16

let record_fit ~(unit_name : string) ~(binder : string) ~(step : string) : unit =
  let key = (unit_name, binder, step) in
  Hashtbl.replace fits key (1 + Option.value ~default:0 (Hashtbl.find_opt fits key))

(* the one trip of a loop of at most one: its body at its first index *)
let only_trip (v : string) (lo : idx) (body : S.prog) : S.prog =
  S.map_indices (fun e -> fold (subst_idx [ (v, lo) ] e)) body

(* the declared-step loops of a unit's body, counted by binder and printed step *)
let clocked_loops (body : S.prog) : (string * string, int) Hashtbl.t =
  let h = Hashtbl.create 8 in
  let rec go (p : S.prog) =
    match p with
    (* `empty-ranges`: a loop of one trip at most is its body at its only index (C6 spans and C6
       trips read it so) *)
    | S.ForRange (v, lo, hi, _, b) when !empty_ranges && Sysc_ir.at_most_one lo hi -> go (only_trip v lo b)
    | S.ForRange (v, _, _, per, b) ->
        if S.declared_step v per then begin
          let k = (v, pp (fold per)) in
          Hashtbl.replace h k (1 + Option.value ~default:0 (Hashtbl.find_opt h k))
        end;
        go b
    | S.Seq (a, b) ->
        go a;
        go b
    | S.Guard (_, b) | S.GuardNot (_, b) -> go b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> go b) arms
    | S.Skip | S.Op _ | S.Call _ -> ()
  in
  go body;
  h

(* each loop of the unit with this binder and step has a proof: the proofs are counted, not
   attached to a loop *)
let all_fit ~(unit_name : string) ~(binder : string) ~(step : string)
    (clocked : (string * string, int) Hashtbl.t) : bool =
  match (Hashtbl.find_opt fits (unit_name, binder, step), Hashtbl.find_opt clocked (binder, step)) with
  | Some proofs, Some loops -> proofs >= loops
  | _ -> false

let reset () =
  empty_ranges := false;
  Hashtbl.reset fits
