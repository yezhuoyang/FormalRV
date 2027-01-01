(* A program before and after compilation.  The source runs by the meaning of `.prog` (`Dense_state`), its compiled
   form by the meaning of `.qppm` (`Qppm_statevector`), from the same state and with the same outcomes in the
   program's records: the final states must be equal, and the outcomes equally probable.  Its `resource` rows must
   hold (`Resource_rows`). *)
open Formalrv_compile

type failure =
  | Refused of string  (** the compiler refuses a valid program *)
  | Different of string  (** the compiled program does something else *)
  | Crashed of string  (** an exception that is not a refusal *)

let describe = function
  | Refused m -> "refused: " ^ m
  | Different m -> "different: " ^ m
  | Crashed m -> "crashed: " ^ m

(* the compiled form; the history of the rewriting must account for every line of it *)
let compile text =
  let path = Filename.temp_file "program" ".prog" in
  Fun.protect
    ~finally:(fun () -> Sys.remove path)
    (fun () ->
      Out_channel.with_open_bin path (fun out -> output_string out text);
      let compiled = Progc.compile_path path in
      ignore (Progc.history path);
      compiled)

(* the ways in which the next stage rewrites the loops of a program with numbers for its parameters *)
let loop_forms =
  [
    ("loops-from-zero", fun file -> Some (fst (Loops_from_zero.apply file)));
    ("wires-in-range", fun file -> Some (fst (Wires_in_range.apply (fst (Loops_from_zero.apply file)))));
    ("written-out", Written_out.apply);
  ]

(* the first form in which the program does something else *)
let other_statements params (file : Qppm_ast.qppm_file) : failure option =
  let bindings = List.filter (fun (name, _) -> List.mem name file.params) params in
  match Qppm_specialize.apply ~bindings file with
  | exception Qppm_specialize.Refused m -> Some (Refused m)
  | file, _ ->
      let statements = Statements.run file in
      List.find_map
        (fun (name, form) ->
          match form file with
          | None -> None
          | Some written when Statements.run written = statements -> None
          | Some _ -> Some (Different ("the statements after " ^ name))
          | exception error -> Some (Crashed (name ^ ": " ^ Printexc.to_string error)))
        loop_forms

(** How the compiled form of [text] differs from the run of [steps] on [width] wires, if it does. [params]
    gives the parameters their values, and [seed] chooses the outcomes. *)
let failure ~seed ~params ~width ~steps text : failure option =
  let rng = Random.State.make [| seed |] in
  let source = Dense_state.run rng width steps in
  match compile text with
  | exception Prog.Perr m -> Some (Refused m)
  | exception error -> Some (Crashed (Printexc.to_string error))
  | text -> (
      match Qppm_parse.parse_file text with
      | exception error -> Some (Crashed ("the .qppm is not readable: " ^ Printexc.to_string error))
      | file -> (
          let state = Qppm_statevector.create seed in
          (* the compiled program can have scratch wires above the wires of the source *)
          let register = Prog.eval_e params (Option.get file.prog_qubits) in
          let data = List.init register (fun q -> (Qppm_ast.Q, q)) in
          Qppm_statevector.seed_inputs state (List.filteri (fun q _ -> q < width) data);
          let outcome reg slot =
            if reg = Qppm_ast.C then Hashtbl.find_opt source.outcomes (slot - register) else None
          in
          let final =
            Array.init (1 lsl register) (fun x -> if x < 1 lsl width then source.state.(x) else Complex.zero)
          in
          let body = Option.get file.prog_body in
          match
            Qppm_statevector.run state file ~outcome params body;
            Qppm_statevector.reduced state data
          with
          | exception Failure m -> Some (Different m)
          | exception error -> Some (Crashed ("the .qppm does not run: " ^ Printexc.to_string error))
          | reduced -> (
              if Dense_state.overlap final reduced < 1. -. 1e-6 then Some (Different "the final state")
              else if Float.abs (state.forced -. source.probability) > 1e-6 *. source.probability then
                Some (Different "the probability of the outcomes")
              else
                match Resource_rows.wrong ~params text file with
                | Some row -> Some (Different row)
                | None -> other_statements params file
                | exception error -> Some (Crashed ("the resource rows: " ^ Printexc.to_string error)))))

(** The same for the text of a program, read by the compiler's own reader. *)
let failure_of_text ~seed ~params text : failure option =
  let file = Prog.parse_file text in
  let width = Prog.eval_e params (List.hd file.fprograms).pqubits in
  failure ~seed ~params ~width ~steps:(Source_run.unroll file params) text
