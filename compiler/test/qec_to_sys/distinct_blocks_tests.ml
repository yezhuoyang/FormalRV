(* Distinct_blocks against all values: two blocks that it shows to be different are different at every trip of the
   loops around the statement that the unit's `requires` admit. *)
open Formalrv_compile
open Gexpr

let machine =
  Sysc_machine.of_text
    "machine { qubits: 1000 total, decoders: 1 total, factories: 1 total, classical_data_bandwidth: 1 \
     bits/us, qubit_routing_bandwidth: 1 qubits/us, ancilla_bandwidth: 1 qubits/us, max_parallel_gates: 1 \
     total, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 100 \
     ns, decoder_latency_ns: 20000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns, \
     decoder_window_rounds: 8 total }\n"

(* the environment of a statement in a unit with these loops around it, innermost first *)
let under requires loops : Expand_env.env =
  Hashtbl.replace Expand_env.unit_requires "g" (Requires.parse requires);
  let e =
    Expand_env.of_unit ~code:(Code.rotated_surface 3) ~machine ~data_family:"L" ~families:None ~qec_gadgets:[]
      ~unshifted:false ~program:false ~reserved:[] "g" []
  in
  e.loops <- loops;
  e

let random = Random.State.make [| 20270102 |]
let below n = Random.State.int random n
let value env = idx_eval (fun v -> List.assoc v env)

(* a·n + b·i + c, and at times less a number, where the subtraction can stop at 0 *)
let wire () =
  let sum = Add (Add (Mul (Lit (below 3), Var "n"), Mul (Lit (below 3), Var "i")), Lit (below 6)) in
  match below 4 with 0 -> Sub (sum, Lit (1 + below 4)) | 1 -> Sub (Lit (5 + below 5), sum) | _ -> sum

let block x =
  match below 5 with
  | 0 -> Lit (below 4)
  | 1 -> Add (Div (x, Lit 4), Lit (1 + below 2))
  | 2 -> Sub (Div (x, Lit 4), Lit (1 + below 2))
  | _ -> Div (x, Lit 4)

(* the loop of one trip that the cat-measure pass writes for the remainder [r] of a wire *)
let arm name x r = (name, Lit 0, fold (Qec_ast.idx_equal (Mod (x, Lit 4)) (Lit r)))

let soundness () =
  let shown = ref 0 and missed = ref 0 in
  for _ = 1 to 2_000 do
    let least = below 4 and trips = 1 + below 6 in
    let x = wire () and y = wire () in
    let a = block x and b = block (if below 3 = 0 then x else y) in
    let arms = List.filteri (fun i _ -> i < below 3) [ arm "v" x (below 4); arm "w" y (below 4) ] in
    let loops = arms @ [ ("i", Lit 0, Lit trips) ] in
    let e = under (Printf.sprintf "%d ≤ n ∧ n ≤ 9" least) loops in
    let reached env = List.for_all (fun (_, _, hi) -> value env hi > 0) arms in
    let points =
      List.concat_map
        (fun n -> List.init trips (fun i -> [ ("n", n); ("i", i) ]))
        (List.init (10 - least) (fun k -> least + k))
      |> List.filter reached
    in
    let different = List.for_all (fun env -> value env a <> value env b) points in
    if Distinct_blocks.shown e a b then (
      incr shown;
      if not different then
        failwith (Printf.sprintf "distinct blocks: %s and %s are one block at a trip" (pp a) (pp b)))
    else if different && points <> [] then incr missed
  done;
  Printf.printf "distinct blocks: %d pairs shown, each different at every trip; %d others are different too\n"
    !shown !missed;
  assert (!shown > 500)

(* A step of the IonQ program's GCD: whether 3·tr ∸ 3 is 0 says which of two registers a wire is in. The second wire
   is its register's first, so the arm for its remainder 1 has no trip; the prover has to see that. *)
let registers () =
  let num n = Lit n and tr = Var "tr" in
  let is_zero x = Sub (num 1, x) in
  let positive x = is_zero (is_zero x) in
  let either x first second = Add (Mul (positive x, first), Mul (is_zero (positive x), second)) in
  let three = Mul (num 3, tr) in
  let less k = Sub (three, num k) and other k = Add (Sub (num k, three), num 949) in
  let a = Sub (either (less 3) (Add (Sub (Add (Var "D", num 603), tr), num 1)) (other 3), num 603) in
  let b = Sub (either (less 2) (num 955) (other 2), num 955) in
  let loops =
    [ arm "w" a 0; arm "v" b 1; ("e", num 0, is_zero (positive (Var "i"))); ("i", num 0, Sub (tr, num 1)) ]
  in
  let bounded = pp (Add (either three (Sub (Add (Var "D", num 603), tr)) (num 949), num 1)) ^ " ≤ 955" in
  Distinct_blocks.shown (under bounded loops) (Div (a, num 4)) (Div (b, num 4))

let () =
  soundness ();
  if not (registers ()) then failwith "distinct blocks: the GCD step's two registers are not told apart";
  print_endline "distinct blocks: the two registers of a GCD step are told apart"
