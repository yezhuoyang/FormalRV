(* Following a fault (compiler/lib/prog_to_qppm/fault_locations.ml) against the state-vector simulator: for every
   fault at every location of a run, the faulty run with its outcomes is the ideal run whose outcomes differ in the
   records that are listed, with the listed error at its end. *)
open Formalrv_compile
open Qppm_ast
open Fault_locations
module S = Qppm_statevector

(* Every step of a run in turn; a branch runs if its record says so.  [outcome] may fix a measurement. *)
let execute st ~outcome ~after steps =
  let value r = Option.value (Hashtbl.find_opt st.S.records r) ~default:false in
  let rec go s =
    (match s.action with
    | Measure (p, r) -> Hashtbl.replace st.S.records r (S.measure ?forced:(outcome s) st p)
    | Prepare (species, (_, first) :: _) -> S.prepare st species first
    | Prepare (_, []) -> ()
    | Frame p -> S.apply_pauli st p
    | Rotate _ -> failwith "no rotation here"
    | Parity (from, into) ->
        Hashtbl.replace st.S.records into (List.fold_left (fun b r -> b <> value r) false from)
    | When (r, wanted, body) -> if value r = wanted then List.iter go body);
    after s
  in
  List.iter go steps

let sites_of steps =
  let rec of_step s =
    match s.action with
    | Measure (p, _) | Frame p | Rotate p -> List.map fst p
    | Prepare (_, sites) -> sites
    | When (_, _, body) -> List.concat_map of_step body
    | Parity _ -> []
  in
  List.sort_uniq compare (List.concat_map of_step steps)

(* All amplitudes on [sites], up to a global phase. *)
let vector st sites =
  let bits = List.map (S.bit st) sites in
  let out = Array.make (1 lsl List.length sites) Complex.zero in
  Hashtbl.iter
    (fun key a ->
      let v =
        List.fold_left
          (fun (v, i) b -> ((if key land (1 lsl b) <> 0 then v lor (1 lsl i) else v), i + 1))
          (0, 0) bits
      in
      out.(fst v) <- a)
    st.S.amps;
  out

let same_state a b =
  let inner = ref Complex.zero in
  Array.iteri (fun i x -> inner := Complex.add !inner (Complex.mul (Complex.conj x) b.(i))) a;
  Float.abs (Complex.norm !inner -. 1.) < 1e-9

let source body = "program[q: 4, c: 6]:\n" ^ body

let quarter q a m =
  Printf.sprintf
    "  prepare |Y+> -> anc[%d]\n\
    \  measure %s Z anc[%d] -> m[%d]\n\
    \  measure X anc[%d] -> m[%d]\n\
    \  when m[%d]:\n\
    \    frame %s\n\
    \  when m[%d]:\n\
    \    frame %s\n"
    a q a m a (m + 1) m q (m + 1) q

let programs =
  [
    ( "bell",
      source
        (quarter "Z q[0] X q[1]" 0 0 ^ quarter "X q[1]" 1 2
       ^ "  measure Z q[0] -> c[0]\n  measure Z q[1] -> c[1]\n  when c[0]:\n    frame X q[2]\n") );
    ( "frames and a T state",
      source
        (quarter "X q[0] Y q[2]" 0 0
       ^ "  prepare |T> -> anc[1]\n  measure Z q[0] Z anc[1] -> m[2]\n  frame Z q[2]\n  when m[2]:\n"
       ^ "    prepare |Y+> -> anc[2]\n\
         \    measure Z q[0] Z anc[2] -> m[3]\n\
         \    measure X anc[2] -> m[4]\n\
         \    when m[3]:\n\
         \      frame Z q[0]\n"
       ^ "  measure X anc[1] -> m[5]\n  when m[5]:\n    frame Z q[0]\n  measure X q[2] -> c[0]\n") );
    ( "a loop, a call and a guard",
      "gadget join(a):\n  measure Z q[a] Z q[a+1] -> m[a]\n  when !m[a]:\n    frame X q[a+1]\n\n"
      ^ source
          "  for 0 <= i < 2:\n\
          \    join(i) @ id()\n\
          \    measure X q[i] -> c[i]\n\
          \  join(0) @ shift(2)\n\
          \  measure Y q[2] Y q[3] -> c[4]\n" );
  ]

let followed = ref 0
and lost = ref 0

let check name text =
  let file = Qppm_parse.parse_file text in
  let steps = run file [] in
  let sites = sites_of steps in
  let start seed =
    let st = S.create seed in
    S.seed_inputs st (List.filter (fun (r, _) -> r = Q) sites);
    st
  in
  List.iteri
    (fun n (at, later) ->
      List.iter
        (fun fault ->
          let s = spread later fault in
          if s.lost <> None then incr lost
          else
            List.iter
              (fun seed ->
                (* the ideal run, its outcomes in order *)
                let ideal = start seed and outcomes = ref [] and reached = ref false in
                execute ideal
                  ~outcome:(fun _ -> None)
                  steps
                  ~after:(fun step ->
                    if step == at then reached := true;
                    match step.action with
                    | Measure (_, r) -> outcomes := (step, Hashtbl.find ideal.S.records r) :: !outcomes
                    | _ -> ());
                if !reached then begin
                  incr followed;
                  let faulty = start seed in
                  let flips step =
                    List.exists (function t, Wrong_outcome _ -> t == step | _ -> false) s.events
                  in
                  execute faulty steps
                    ~outcome:(fun step ->
                      match step.action with
                      | Measure _ -> Some (List.assq step !outcomes <> flips step)
                      | _ -> None)
                    ~after:(fun step ->
                      if step == at then
                        match fault with
                        | Error e -> S.apply_pauli faulty e
                        | Flip r -> Hashtbl.replace faulty.S.records r (not (Hashtbl.find faulty.S.records r)));
                  S.apply_pauli ideal s.error;
                  let say what = Printf.ksprintf failwith "%s: location %d, seed %d: %s" name n seed what in
                  Hashtbl.iter
                    (fun r v ->
                      if Hashtbl.find faulty.S.records r <> v <> List.mem r s.records then
                        say (record_text r ^ " is not as predicted"))
                    ideal.S.records;
                  if not (same_state (vector ideal sites) (vector faulty sites)) then
                    say ("the state is not as predicted: " ^ pauli_text s.error)
                end)
              [ 1; 2; 3 ])
        (faults at))
    (locations steps)

let () =
  List.iter (fun (name, text) -> check name text) programs;
  Printf.printf "%d faulty runs as predicted; %d faults change the branch\n" !followed !lost;
  assert (!followed > 300 && !lost > 0)
