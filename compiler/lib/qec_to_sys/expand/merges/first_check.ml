(* P2 expand, merges: how the first check of a merge's rounds is measured, and the rounds so made. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks
open Merge_round
open Cat_rounds

type t =
  | One_qubit (* the ladders of all factors from one check qubit *)
  | Chunks of (string * qubit) list list * bool
    (* a product of literal factors: its gates in chunks, one for each qubit of a cat, and its sign *)
  | Family of Qec_ast.fan (* a cat with its root on the fixed factors and a qubit for each member *)
  | Labelled of Spread_cats.labelled (* `cat-labels` *)

(* A product of literal factors in chunks, if a cat is worth its preparation *)
let chunks c : t option =
  let rows = List.map (fun m -> row_gates c m.factor m.index) c.members in
  let gates = List.concat_map fst rows in
  let negative = List.length (List.filter snd rows) mod 2 = 1 in
  (* the parity reads m cat bits and writes one in a frame update: m + 1 bits within the machine's classical
     capacity *)
  let machine = c.e.machine in
  let widest = (machine.Sysc_machine.classical_bw * machine.Sysc_machine.frame_ns / 1000) - 1 in
  let sites = List.length gates in
  let size = max (if !seam_layer then 1 else cat_chunk) ((sites + widest - 1) / max 1 widest) in
  if (if !seam_layer then sites < 2 else sites <= 2 * cat_chunk) || widest < 3 then None
  else
    let rec cut cut_off chunk n = function
      | [] -> List.rev (if chunk = [] then cut_off else List.rev chunk :: cut_off)
      | gate :: rest when n = size -> cut (List.rev chunk :: cut_off) [ gate ] 1 rest
      | gate :: rest -> cut cut_off (gate :: chunk) (n + 1) rest
    in
    Some (Chunks (cut [] [] 0 gates, negative))

let choose c : t =
  let literal = not (dispatched c) in
  match c.merge.mfan with
  | None -> if !cat_checks && literal then Option.value (chunks c) ~default:One_qubit else One_qubit
  | Some fn ->
      let first_is_literal () =
        let _, index, _ = family_member fn fn.flo in
        index <> None
      in
      if !cat_checks && literal && first_is_literal () && members_injective ~unit_name:c.e.unit_name fn then
        Family fn
      else if
        !cat_labels && !cat_checks && !seam_layer && c.e.families = None
        && (not (is_port fn.ffactor))
        (* members selected by source cells (`mask=input`): each runs under its guard *)
        && fn.finput
        && fn.frec = None && literal
      then
        match labelled_members fn with
        | Some members -> Labelled { family = fn; runs = label_runs members }
        | None -> One_qubit
      else One_qubit

(* A family on a cat.  Its members are distinct blocks: proved by `members_injective`, the cat's condition. *)
let family_rounds c fixed (fn : Qec_ast.fan) =
  ensure_cat_table ();
  let members = Sub (fn.fhi, fn.flo) in
  let size = fold (Add (Lit 1, members)) in
  let v = fresh c.e "rv_fan" in
  let f, index, mask = family_member fn (Var v) in
  let index = Option.get index in
  let present body =
    if fn.frec = None then when_present c.e mask body else member_present c.e fn (Var v) body
  in
  let every body = For (v, fn.flo, fn.fhi, present body) in
  let number = fold (Sub (Var v, fn.flo)) in
  Hashtbl.replace family_binders v ();
  if !seam_layer then begin
    (* the table's layers for the members, and enough more for the sites of each *)
    let sites = List.length (fst (row_gates c f index)) in
    let first = Spread_cats.fixed_qubits fixed in
    let size' = fold (Add (Lit first, Mul (members, Lit sites))) in
    let layers =
      match fold size' with
      | Lit n -> Lit (ceil_log2 n)
      | _ -> fold (Add (Arr (cat_layers_table, size), Lit (ceil_log2 (max first sites))))
    in
    let others qubit =
      seq (Spread_cats.others fixed qubit) (every (Spread_cats.member c fixed qubit ~at:number f index))
    in
    rounds c { size = size'; layers; root = Spread_cats.root fixed; others }
  end
  else
    let root qubit = List.map (fun m -> ladder c ~ctl:qubit m.factor m.index) c.members in
    let others qubit = every (ladder c ~ctl:(qubit number) f index) in
    rounds c { size; layers = Arr (cat_layers_table, size); root; others }

let chunk_rounds c chunks negative =
  let size = List.length chunks in
  let root qubit = controlled qubit (List.hd chunks) @ sign qubit negative in
  let others qubit =
    seq_all (List.mapi (fun i chunk -> seq_all (controlled (qubit (Lit i)) chunk)) (List.tl chunks))
  in
  rounds c { size = Lit size; layers = Lit (ceil_log2 size); root; others }

(* The rounds, and the statements that follow the merge's extraction *)
let rounds c fixed ladders : t -> prog * prog = function
  | Labelled l -> Spread_cats.labelled_rounds ~plant:(labelled_plant ()) c fixed l
  | Chunks (chunks, negative) -> chunk_rounds c chunks negative
  | Family fn -> family_rounds c fixed fn
  | One_qubit ->
      let rounds = with_workspace c.literal_fans (Merge_round.rounds c ladders) in
      (with_workspace c.fan_calls rounds, Skip)
