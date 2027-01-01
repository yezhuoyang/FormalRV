(* A bounded regression of accumulator reduction, not a Pinnacle paper audit.
   Expand the actual source with the production reader and Source_events;
   test its reversible classical gates on every valid small basis input. *)
open Formalrv_compile
open Prog
open Event_index
open Prog_events

let require label condition = if not condition then failwith ("Pinnacle accumulator regression: " ^ label)
let source_relative = "FormalRV/Examples/Pinnacle/AccumulatorReduction.prog"

let rec find_source directory =
  let path = Filename.concat directory source_relative in
  if Sys.file_exists path then path
  else
    let parent = Filename.dirname directory in
    if parent = directory then failwith "pass the AccumulatorReduction.prog stage path"
    else find_source parent

let extract file bits modulus =
  let x =
    Prog_events.extract unitary_options
      ~arrays:(fun _ _ -> None)
      file ~gadget:"pnFourAccumulatorReduce" ~arguments:[ Value bits; Value modulus ]
  in
  require "no envelopes or runtime guards" (x.envelopes = 0 && x.guarded_events = 0);
  Array.iter (fun e -> require "no records" (e.reads = [||] && e.writes = [||])) x.events;
  x.events

(* Deliberately restricted to the three classical reversible gate rules.
   Any other emitted gate fails instead of being silently approximated. *)
let apply events state =
  Array.iter
    (fun e ->
      Array.iter (fun q -> require "wire within allocated banks" (0 <= q && q < Array.length state)) e.quantum;
      let toggle q = state.(q) <- not state.(q) in
      match (e.gate, e.quantum) with
      | "X", [| q |] -> toggle q
      | "CX", [| c; q |] -> if state.(c) then toggle q
      | "CCX", [| a; b; q |] -> if state.(a) && state.(b) then toggle q
      | _ -> failwith ("unsupported basis gate: " ^ e.gate))
    events

let banks bits values =
  let stride = (4 * bits) + 6 in
  let state = Array.make (4 * stride) false in
  List.iteri
    (fun lane value ->
      for bit = 0 to bits - 1 do
        state.((lane * stride) + 1 + (3 * bit)) <- (value lsr bit) land 1 = 1
      done)
    values;
  state

let check_case file bits modulus =
  let events = extract file bits modulus in
  let toffoli = Array.fold_left (fun n e -> n + if e.gate = "CCX" then 1 else 0) 0 events in
  require "declared Toffoli count" (toffoli = 4 * bits * ((10 * (bits + 1)) + 2));
  let cases = ref 0 in
  for a = 0 to modulus - 1 do
    for b = 0 to modulus - 1 do
      for c = 0 to modulus - 1 do
        for d = 0 to modulus - 1 do
          let state = banks bits [ a; b; c; d ] in
          apply events state;
          let expected = banks bits [ (a + b + c + d) mod modulus; b; c; d ] in
          if state <> expected then
            failwith
              (Printf.sprintf "N=%d bits=%d input=(%d,%d,%d,%d): output or workspace mismatch" modulus bits a
                 b c d);
          incr cases
        done
      done
    done
  done;
  Printf.printf "Pinnacle reduction component: bits=%d N=%d cases=%d gates=%d CCX=%d\n%!" bits modulus !cases
    (Array.length events) toffoli;
  !cases

let wrong_uncompute file =
  let changed = ref 0 in
  let rec mutate = function
    | CSeq (a, b) -> CSeq (mutate a, mutate b)
    | CCall (raw, args, placement) when is_reversed raw && callee_of raw = "pnAccumulatorAdd" ->
        incr changed;
        CCall (callee_of raw, args, placement)
    | p -> p
  in
  let gadgets =
    List.map
      (fun g -> if g.dname = "pnFourAccumulatorReduce" then { g with dbody = mutate g.dbody } else g)
      file.fgadgets
  in
  require "exactly one cleanup call mutated" (!changed = 1);
  { file with fgadgets = gadgets }

let () =
  let source = if Array.length Sys.argv = 2 then Sys.argv.(1) else find_source (Sys.getcwd ()) in
  let text = Progc.load_prog source in
  let file = Prog.parse_file text in
  require "the only program entry is the requested reduction example"
    (match file.fprograms with [ p ] -> p.pname = "pnAccumulatorReduction" | _ -> false);
  let errors = Prog_check.errors (Prog_check.check_file ~source:text file) in
  require (String.concat "; " (List.map Prog_check.diag_string errors)) (errors = []);
  (* Exercise the actual lowering too; generation alone certifies no semantics. *)
  ignore (Qppm_parse.parse_file (Progc.compile_path source));
  let cases =
    List.fold_left
      (fun total (bits, modulus) -> total + check_case file bits modulus)
      0
      [ (2, 3); (3, 5); (3, 7) ]
  in
  require "expected exhaustive input count" (cases = 3107);
  let corrupted = extract (wrong_uncompute file) 3 5 in
  let state = banks 3 [ 0; 0; 1; 1 ] in
  apply corrupted state;
  let expected = banks 3 [ 2; 0; 1; 1 ] in
  require "forward-instead-of-inverse cleanup must fail the full-register postcondition" (state <> expected);
  (* This witness keeps the right root sum; only the restored sibling is wrong. *)
  require "negative control preserves root while corrupting a sibling"
    (Array.sub state 0 18 = Array.sub expected 0 18);
  Printf.printf "Pinnacle reduction: %d basis inputs pass; wrong-uncompute control rejected.\n%!" cases
