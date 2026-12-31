(* The physical operations a `.sysprog` listing names, read from its text.

   A second reading of a listing, independent of the compiler's structures: every instruction
   line `@T ns  OP  operands` is counted by its operation, a readout by its basis, and a Hadamard
   also by the register of its operand.  The counts are of instruction lines, not of executions.
   The start T is a number or an expression written with spaces (`@200*(T[0]%2) + 550 ns`): the
   operation is the word after the first `ns`.

   [cat] is the alphabet of a bias-preserving qubit (arXiv:2610.37839): CNOT, the Paulis X and Z
   and readouts in X and Z.  A Hadamard is in it on an ancilla qubit only, where it stands for the
   preparation of |+> (the listing has no preparation in the X basis); the staged compiler's
   `cat-gates` leaves no other.  Entry points: [census], [outside]; tool
   `compiler/bin/gate_alphabet.ml`. *)

type census = {
  gates : (string * int) list (* gate name, instruction lines *);
  readouts_x : int;
  readouts_z : int;
  hadamards_on_data : int;
}

let gate_names = [ "H"; "S"; "Sdg"; "X"; "Z"; "CNOT"; "CZ"; "CY" ]
let cat = [ "CNOT"; "X"; "Z"; "H" ]

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let census (listing : string) : census =
  let counts = Hashtbl.create 8 in
  let rx = ref 0 and rz = ref 0 and hd = ref 0 in
  List.iter
    (fun line ->
      (* the words after the start: the first `ns` ends it *)
      let rec after_start = function
        | "ns" :: op :: rest -> Some (op, rest)
        | _ :: rest -> after_start rest
        | [] -> None
      in
      match String.split_on_char ' ' (String.trim line) |> List.filter (fun w -> w <> "") with
      | at :: words when String.length at > 1 && at.[0] = '@' -> (
          match after_start words with
          | None -> ()
          | Some (op, rest) -> (
              if List.mem op gate_names then begin
                Hashtbl.replace counts op (1 + Option.value ~default:0 (Hashtbl.find_opt counts op));
                if op = "H" && List.exists (fun w -> has w "data[") rest then incr hd
              end
              else if op = "measure" then
                match rest with "basis=X" :: _ -> incr rx | "basis=Z" :: _ -> incr rz | _ -> ()))
      | _ -> ())
    (String.split_on_char '\n' listing);
  {
    gates = List.filter_map (fun g -> Option.map (fun n -> (g, n)) (Hashtbl.find_opt counts g)) gate_names;
    readouts_x = !rx;
    readouts_z = !rz;
    hadamards_on_data = !hd;
  }

(** The gates of [c] that [alphabet] does not hold, and a Hadamard on a data qubit as `H on data`. *)
let outside ~(alphabet : string list) (c : census) : (string * int) list =
  List.filter (fun (g, _) -> not (List.mem g alphabet)) c.gates
  @ if c.hadamards_on_data > 0 then [ ("H on data", c.hadamards_on_data) ] else []

let json (c : census) (out : (string * int) list) : string =
  let pairs l = String.concat ", " (List.map (fun (k, v) -> Printf.sprintf "\"%s\": %d" k v) l) in
  Printf.sprintf
    "{\"gates\": {%s}, \"readouts\": {\"X\": %d, \"Z\": %d}, \"hadamards_on_data\": %d, \"outside\": {%s}}"
    (pairs c.gates) c.readouts_x c.readouts_z c.hadamards_on_data (pairs out)
