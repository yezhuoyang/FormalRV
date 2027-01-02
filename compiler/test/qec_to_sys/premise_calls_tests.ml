(* `premise=NAME:GADGET`: the operation that stands for a call holds every data qubit that the gadget and its callees
   touch and writes every record that they write: small gadgets with a known footprint, which calls are lowered, and
   the addresses, loops and calls without a footprint, which are refused. *)

open Formalrv_compile
open Gexpr
open Sysc_ir

let failed = ref 0

let ok what holds =
  if not holds then begin
    incr failed;
    print_endline ("FAIL " ^ what)
  end

let code = Code.rotated_surface 3
let round = Expand_env.round_helper_name ~port:false None
let table = "rvTestLayers"
let () = Sys_ast.register_table table [| 3; 0; 2; 5; 1 |]
let gadget uname uformals ubody = { uname; uformals; ubody; uprogram = false }
let program ubody = { uname = "program"; uformals = []; ubody; uprogram = true }
let read q = Op (Meas (Sys_ast.BZ, QD q, BQ (Rec, q, Lit 1)))

(* [units] with each call of `g` lowered to the premise `op` *)
let lower units =
  Expand_premise.reset ();
  Expand_premise.premise_calls := [ ("op", "g") ];
  Fun.protect ~finally:Expand_premise.reset (fun () -> Premise_calls.lower ~code units)

let program_of units = List.find (fun u -> u.uprogram) units

let premises body =
  List.filter_map (function Premise (_, sites, bands) -> Some (sites, bands) | _ -> None) (ops_of body)

(* What a run touches, at numbers: data qubits and records, in order and once each. *)

let value = Table_numbers.value
let cells first count = List.init count (fun i -> first + i)

let data_of env sites =
  List.sort_uniq compare (List.filter_map (function QD e -> Some (value env e) | _ -> None) sites)

let records_of env bands =
  let cells = function BQ (Rec, first, count) -> cells (value env first) (value env count) | _ -> [] in
  List.sort_uniq compare (List.concat_map cells bands)

(* 1. Gadgets with a known footprint *)

let holds what units ~data ~records =
  match premises (program_of (lower units)).ubody with
  | [ (sites, bands) ] ->
      let pretty cells = String.concat " " (List.map string_of_int cells) in
      let held = data_of [] sites and written = records_of [] bands in
      ok (Printf.sprintf "%s: holds %s" what (pretty held)) (held = data);
      ok (Printf.sprintf "%s: writes %s" what (pretty written)) (written = records)
  | found -> ok (Printf.sprintf "%s: %d premises" what (List.length found)) false

let loop v lo hi body = For (v, lo, hi, body)

let known_footprints () =
  let g body = gadget "g" [ "a" ] body and call a = program (Call ("g", [ Lit a ])) in
  let holds what ?(others = []) ?(a = 20) body = holds what (others @ [ g body; call a ]) in
  let a = Var "a" and i = Var "i" in
  holds "a loop"
    (loop "i" (Lit 0) (Lit 4) (read (Add (a, i))))
    ~data:[ 20; 21; 22; 23 ] ~records:[ 20; 21; 22; 23 ];
  holds "an address that goes down"
    (loop "i" (Lit 0) (Lit 3) (read (Sub (a, i))))
    ~data:[ 18; 19; 20 ] ~records:[ 18; 19; 20 ];
  holds "a loop without a trip"
    (seq (read a) (loop "i" (Lit 2) (Lit 2) (read i)))
    ~data:[ 20 ] ~records:[ 20 ];
  holds "a loop whose end is the loop's around it"
    (loop "i" (Lit 1) (Lit 4) (loop "j" (Lit 0) i (read (Add (a, Var "j")))))
    ~data:[ 20; 21; 22 ] ~records:[ 20; 21; 22 ];
  holds "a presence loop on the loop around it, which may have its trip at any index"
    (loop "i" (Lit 0) (Lit 2) (loop "j" (Lit 0) (Mod (i, Lit 2)) (read (Add (a, Var "j")))))
    ~data:[ 20 ] ~records:[ 20 ];
  holds "an end read from a listing table"
    (loop "i" (Lit 0) (Arr (table, Lit 2)) (read (Add (a, i))))
    ~data:[ 20; 21 ] ~records:[ 20; 21 ];
  holds "a round of a block" (Call (round, [ a ])) ~data:(cells 20 code.n) ~records:[];
  holds "ranges that meet are one" (seq (read a) (read (Add (a, Lit 1)))) ~data:[ 20; 21 ] ~records:[ 20; 21 ];
  let framed = gadget "h" [ "b"; Expand_env.qec_rec_frame ] (read (Var "b")) in
  holds "a callee's records are in its own frame" ~others:[ framed ]
    (Call ("h", [ Add (a, Lit 1); Lit 100 ]))
    ~data:[ 21 ] ~records:[ 121 ]

(* 2. Which calls are lowered *)

let calls body = fold_prog (fun found -> function Call (name, _) -> name :: found | _ -> found) [] body

let lowered_calls () =
  let g = gadget "g" [] (read (Lit 3)) and copy = gadget "g__s1" [ "a" ] (read (Var "a")) in
  let other = gadget "gate" [] (read (Lit 4)) and unused = gadget "unused" [] (Call ("g", [])) in
  let body =
    seq_all
      [
        loop "t" (Lit 0) (Lit 2) (Call ("g__s1", [ Add (Var "t", Lit 7) ]));
        Guard ([ BQ (Rec, Lit 0, Lit 1) ], Call ("g", []));
        Call ("gate", []);
      ]
  in
  let units = lower [ g; copy; other; unused; program body ] in
  let after = (program_of units).ubody in
  ok "the gadget and its copy are lowered, another gadget is not" (calls after = [ "gate" ]);
  ok "a call in the caller's loop holds the qubit of the trip"
    (List.exists (fun (sites, _) -> data_of [ ("t", 1) ] sites = [ 8 ]) (premises after));
  ok "a gadget that nothing runs keeps its call"
    (calls (List.find (fun u -> u.uname = "unused") units).ubody = [ "g" ])

(* 3. Refusals *)

let refused words ?(others = []) ?(args = [ Lit 5 ]) body =
  let g = gadget "g" [ "a" ] body in
  let caller = gadget "caller" [ "x"; "y" ] (Call ("g", args)) in
  match lower (others @ [ g; caller; program (Call ("caller", [ Lit 1; Lit 2 ])) ]) with
  | _ -> ok ("accepted: " ^ words) false
  | exception Sysc_ir.Refused why -> ok (words ^ ": " ^ why) (Test_support.contains why words)

let refusals () =
  let a = Var "a" and i = Var "i" in
  let over hi body = loop "i" (Lit 0) hi body in
  refused "neither grows nor shrinks with i" (over (Lit 4) (read (Mod (i, Lit 3))));
  refused "spans" ~args:[ Var "x" ] (over (Lit 4) (read (Mul (a, i))));
  refused "trips, not a number at the call" ~args:[ Var "x" ] (over a (read i));
  refused "has the bound" (over (Lit 4) (loop "j" (Mod (i, Lit 3)) (Lit 9) (read (Var "j"))));
  refused "has width" ~args:[ Var "x" ]
    (seq (read (Lit 1)) (Op (Premise ("other", [ QD (Lit 1) ], [ BQ (Rec, Lit 0, a) ]))));
  refused "touches no data qubit" Skip;
  refused "which is no unit" (Call ("missing", []));
  refused "takes 1 values, 2 given" ~args:[ Lit 1; Lit 2 ] (read a);
  refused "nested deeper than 64"
    ~others:[ gadget "h" [ "b" ] (seq (read (Var "b")) (Call ("h", [ Add (Var "b", Lit 1) ]))) ]
    (Call ("h", [ a ]))

let () =
  known_footprints ();
  lowered_calls ();
  refusals ();
  if !failed > 0 then exit 1;
  print_endline "premise calls: footprints, lowered calls and refusals as expected"
