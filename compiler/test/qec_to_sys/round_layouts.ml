(* The layout of a round's ladders (`Layered_round`) on random checks: the gates are the checks' own, on every site the
   gates of different Paulis keep the order of their checks, no site or check qubit has two gates in one step, a split
   ladder keeps its two parts apart, and the order taken is the first with the fewest steps. *)

open Formalrv_compile
open Gexpr
open Sysc_ir

let failed = ref 0

let ok what holds =
  if not holds then begin
    incr failed;
    print_endline ("FAIL " ^ what)
  end

let letters = Code.[| PX; PY; PZ |]
let any state choices = choices.(Random.State.int state (Array.length choices))

let random_check state sites : Code.oper =
  let kind = any state letters and mixed = Random.State.int state 3 = 0 in
  let site i =
    if Random.State.bool state then Some (i, if mixed then any state letters else kind) else None
  in
  { negative = Random.State.int state 8 = 0; sites = List.filter_map site (List.init sites Fun.id) }

let circuit j =
  let outcome = BQ (Syn, Lit j, Lit 1) in
  Check_circuit.of_check ~anc:(QG ("c", Lit j)) ~dq:(fun i -> QD (Lit i)) ~out:outcome

let position item l = Option.get (List.find_index (( = ) item) l)
let distinct l = List.length (List.sort_uniq compare l) = List.length l

let well_laid (checks : Code.oper array) ladder split order =
  let placed = Layered_round.layout ~split ladder order in
  let rows = List.concat_map (fun j -> List.map (fun gate -> (j, gate)) (ladder j)) order in
  let step gate = fst (List.find (fun (_, g) -> g = gate) placed) in
  let in_order (i, ((q, p, _) as a)) (j, ((q', p', _) as b)) =
    i = j || q <> q' || p = p' || position i order < position j order = (step a < step b)
  in
  let apart j =
    match split j with
    | None -> true
    | Some k ->
        let first, rest =
          List.partition (fun (i, _) -> i < k) (List.mapi (fun i g -> (i, step g)) (ladder j))
        in
        let before a b = List.for_all (fun (_, s) -> List.for_all (fun (_, t) -> s < t) b) a in
        before first rest || before rest first
  in
  List.sort compare (List.map snd placed) = List.sort compare (List.map snd rows)
  && List.for_all (fun a -> List.for_all (in_order a) rows) rows
  && distinct (List.map (fun (t, (q, _, _)) -> (t, q)) placed)
  && List.for_all (fun j -> distinct (List.map step (ladder j)) && apart j) order
  && Array.length checks = List.length order

let steps ladder split order = Layered_round.(depth (layout ~split ladder order))

let case state =
  let checks = Array.init (1 + Random.State.int state 7) (fun _ -> random_check state 7) in
  let circuits = Array.mapi circuit checks in
  let ladder j = circuits.(j).Check_circuit.ladder in
  let halves = Random.State.bool state in
  let split j = if halves && List.length (ladder j) = 4 then Some 2 else None in
  let rows = List.init (Array.length checks) Fun.id in
  let orders = Layered_round.orders checks ~given:(List.rev rows) rows in
  let order, gates = Layered_round.place ~split orders ladder in
  let fewest = List.fold_left (fun m o -> min m (steps ladder split o)) max_int orders in
  let chosen = Layered_round.layout ~split ladder order in
  let by_step = List.stable_sort (fun (a, _) (b, _) -> compare a b) chosen in
  List.for_all (fun o -> List.sort compare o = rows && well_laid checks ladder split o) orders
  && Some order = List.find_opt (fun o -> steps ladder split o = fewest) orders
  && gates = List.map (fun (_, (_, _, gate)) -> gate) by_step

let () =
  let state = Random.State.make [| 20270102 |] in
  let cases = List.init 2000 (fun _ -> case state) in
  ok "2,000 random rounds are laid out as their checks one after another" (List.for_all Fun.id cases);
  (* four checks on one site, two X and two Z: the letters take turns only as the order of the checks asks *)
  let single letter : Code.oper = { negative = false; sites = [ (0, letter) ] } in
  let checks = Array.map single Code.[| PX; PZ; PX; PZ |] in
  let circuits = Array.mapi circuit checks in
  let ladder j = circuits.(j).Check_circuit.ladder and split _ = None in
  ok "X, Z, X, Z on one qubit: four steps" (steps ladder split [ 0; 1; 2; 3 ] = 4);
  (* only the order with the Z check last takes three steps *)
  let all letter sites : Code.oper = { negative = false; sites = List.map (fun i -> (i, letter)) sites } in
  let checks = Code.[| all PZ [ 0; 2; 3 ]; all PX [ 0 ]; all PX [ 0; 3 ] |] in
  let circuits = Array.mapi circuit checks in
  let ladder j = circuits.(j).Check_circuit.ladder in
  let orders = Layered_round.orders checks ~given:[ 0; 1; 2 ] [ 0; 1; 2 ] in
  let order, _ = Layered_round.place orders ladder in
  ok "Z last: three steps" (order = [ 1; 2; 0 ] && steps ladder split order = 3);
  (* runs of slots: each as long as its step lasts *)
  let step a b = if b - a < 10 then Some (b - a) else None in
  ok "runs of equal steps"
    (Slot_runs.of_list ~step [ 0; 2; 4; 7; 10; 30; 31 ]
    = [ ([ 0; 2; 4 ], Some 2); ([ 7; 10 ], Some 3); ([ 30; 31 ], Some 1) ]);
  ok "no item, no run" (Slot_runs.of_list ~step [] = []);
  if !failed > 0 then exit 1;
  print_endline "round layouts: 2,000 random rounds, runs of slots"
