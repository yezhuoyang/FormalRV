(* P2 expand, merges: cats with one qubit per site (`seam-layer`).  The root carries the first site of the fixed
   factors, cat qubit q + 1 their site q + 1, and the members of a family their rows after those. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks
open Merge_round
open Cat_rounds

(* The gates of the fixed factors, as one row *)
type fixed = { gates : (string * qubit) list; negative : bool }

let fixed_of c =
  let rows = List.map (fun m -> row_gates c m.factor m.index) c.members in
  { gates = List.concat_map fst rows; negative = List.length (List.filter snd rows) mod 2 = 1 }

(* the cat qubits that the fixed factors use, and the number of them that are not the root *)
let fixed_qubits fixed = max 1 (List.length fixed.gates)
let after_root fixed = max 0 (List.length fixed.gates - 1)

let root fixed qubit =
  (match fixed.gates with [] -> [] | first :: _ -> controlled qubit [ first ]) @ sign qubit fixed.negative

(* each gate from a cat qubit of its own, the first from that at [from 0] *)
let one_each qubit from gates = List.mapi (fun i (g, q) -> Op (G2 (g, qubit (from i), q))) gates

let others fixed qubit =
  seq_all (one_each qubit (fun i -> Lit i) (match fixed.gates with [] -> [] | _ :: rest -> rest))

(* The member number [at] of a family, its factor [f] at the literal [index] *)
let member c fixed qubit ~at f index =
  let gates, negative = row_gates c f index in
  let sites = List.length gates in
  let from i = fold (Add (Lit (after_root fixed), Add (Mul (at, Lit sites), Lit i))) in
  seq_all (one_each qubit from gates @ sign (qubit (from 0)) (negative && sites > 0))

(* ---- `cat-labels`: a family whose members are literal blocks and labels ---- *)

(* Its runs of members of one label (`Expand_checks.label_runs`) *)
type labelled = { family : Qec_ast.fan; runs : (int * int * int * int * int * int) list }

let member_count l = List.fold_left (fun total (_, _, _, _, _, n) -> total + n) 0 l.runs

(* the cat qubits of a member: as many as the heaviest row among the labels has sites *)
let member_qubits c l =
  let f = l.family.ffactor in
  let code = factor_code c.e f in
  List.fold_left
    (fun most (label, _, _, _, _, _) -> max most (List.length (factor_row code f.lkind label).Code.sites))
    1 l.runs

(* The rounds of the family.  [plant] is a planted fault of the tests (`Expand_checks.labelled_plant`). *)
let labelled_rounds ?(plant = 0) c fixed l : prog * prog =
  let each = member_qubits c l and count = member_count l in
  let size = fixed_qubits fixed + (count * each) in
  (* a run, [first] the number of members before it *)
  let run qubit first (label, v0, dv, b0, db, n) =
    let t = fresh c.e "rv_fan" in
    let linear start step =
      if n = 1 then Lit start
      else if step >= 0 then fold (Add (Lit start, Mul (Lit step, Var t)))
      else fold (Sub (Lit start, Mul (Lit (-step), Var t)))
    in
    let planted = first + n = count in
    let block = linear (if plant = 2 && planted then b0 + 1 else b0) db in
    let gates, negative = row_gates c { l.family.ffactor with patch = block; logical = Lit label } label in
    let gates = if plant = 1 && planted then List.tl gates else gates in
    let from i =
      fold (Add (Lit (after_root fixed + (first * each) + i), if n = 1 then Lit 0 else Mul (Lit each, Var t)))
    in
    let body =
      seq_all (one_each qubit from gates @ sign (qubit (from 0)) (negative && gates <> []))
      |> member_present c.e l.family (linear v0 dv)
    in
    if n = 1 then body
    else begin
      (* the trips of a run are on different blocks *)
      Hashtbl.replace family_binders t ();
      For (t, Lit 0, Lit n, body)
    end
  in
  let members qubit =
    let write first ((_, _, _, _, _, n) as r) = (first + n, run qubit first r) in
    let _, loops = List.fold_left_map write 0 l.runs in
    seq (others fixed qubit) (seq_all loops)
  in
  rounds c { size = Lit size; layers = Lit (ceil_log2 size); root = root fixed; others = members }
