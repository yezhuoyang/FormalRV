(* corpus.ml — the programs whose compiled stages are stored in the repository: where each one lies, and the options it
   is compiled with. A new one needs one line in `programs`. *)

open Prog

type program = {
  source : string;  (** the `.prog`, from the root of the repository *)
  stages : string;  (** the compiled stages without their suffix *)
  toffoli : Pass_select.tof_form;  (** the form that the Lean statement about the stored `.qppm` names *)
  reserved_slots : bool;
      (** it keeps the scratch wires of its controls in its own registers, at the places that
          `FormalRV/Examples/Shor/Slots.lean` proves to be free *)
}

(** [stored folder name]: the stages lie in [folder], and so does the source unless [source] is given. *)
let stored ?source ?(toffoli = Pass_select.TofOff) ?(reserved_slots = false) folder name =
  let stages = folder ^ "/" ^ name in
  (name, { source = Option.value source ~default:(stages ^ ".prog"); stages; toffoli; reserved_slots })

(** The sources of the three arithmetic programs lie beside their Lean proofs, which name these paths. *)
let programs =
  [
    stored "FormalRV/Examples/Primer" "primer";
    stored "FormalRV/Examples/DJ" "DJ";
    stored "FormalRV/Examples/Grover" "Grover";
    stored "FormalRV/Examples/MeasAdder" "MeasAdder";
    stored "FormalRV/Examples/Lookup" "Lookup";
    stored "FormalRV/Examples/Shor" "Shor" ~reserved_slots:true;
    stored "FormalRV/Examples/Cuccaro" "cuccaro" ~source:"FormalRV/Arithmetic/Cuccaro/cuccaro.prog";
    stored "FormalRV/Examples/Gidney" "gidney" ~source:"FormalRV/Arithmetic/RippleCarryAdder/gidney.prog";
    stored "FormalRV/Examples/ModMult" "modmult" ~source:"FormalRV/Arithmetic/ModMult/modmult.prog";
    stored "FormalRV/Examples/DJ" "DJLegacy";
    stored "FormalRV/Examples/Grover" "GroverLegacy";
    stored "FormalRV/Examples/Lookup" "LookupLegacy";
    stored "FormalRV/Examples/MeasAdder" "MeasAdderLegacy";
    stored "FormalRV/Examples/Shor" "ShorLegacy" ~reserved_slots:true;
    stored "FormalRV/Examples/Pauli" "Pauli";
    stored "FormalRV/Examples/PauliSeq" "PauliSeq";
    stored "FormalRV/Examples/PauliLoop" "PauliLoop";
    stored "FormalRV/Examples/PauliCond" "PauliCond";
    stored "FormalRV/Examples/PauliCall" "PauliCall";
    (* Each Toffoli of these papers goes through one CCZ-type state, also where its window is open. Gidney2025 corrects
       by AutoCCZ, the method that its paper cites. *)
    stored "FormalRV/Audit/GidneyEkera2021" "GE2021" ~toffoli:TofAutoOpen;
    stored "FormalRV/Audit/Gidney2025" "Gidney2025" ~toffoli:TofAutoOpen;
    stored "FormalRV/Audit/CainXu2026" "CainXu2026" ~toffoli:TofPlainOpen;
    stored "FormalRV/Audit/Textbook" "Textbook" ~reserved_slots:true;
  ]

let names = List.map fst programs

(** The program of a name, or of a path to a `.prog`. A path that is not in the table has its stages beside
    it. *)
let find (name : string) : program =
  match List.assoc_opt name programs with
  | Some program -> program
  | None when Filename.check_suffix name ".prog" -> (
      match List.find_opt (fun (_, program) -> program.source = name) programs with
      | Some (_, program) -> program
      | None ->
          snd
            (stored ~source:name (Filename.dirname name) (Filename.remove_extension (Filename.basename name)))
      )
  | None ->
      err "`%s` is neither a path to a `.prog` nor a program of the repository: %s" name
        (String.concat ", " names)
