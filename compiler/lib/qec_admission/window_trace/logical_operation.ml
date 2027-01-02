(* The logical operations of a gadget's stage, as Qec_window_trace compares them. *)

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun m -> raise (Unsupported m)) fmt

(* an operand before naming: a data qubit, or a qubit of a LogicalAncilla block (created in the unit: creation
   and block of its band; or not) *)
type operand =
  | OData of string * int * int
  | OFresh of int * int * int (* creation, block of its band, label *)
  | OOuter of string * int * int (* a LogicalAncilla block no statement of the unit creates *)

(* what an operation reads: an outcome of the unit, a source cell, or record bits nothing of the unit writes *)
type read =
  | ROut of int
  | RSrc of string
  | RRec of string
  | RIn of string (* a condition on the program's input, as text: no resource *)

type op = {
  kind : string; (* with its literal payload *)
  ops : (operand * string) list (* operand and role (the Pauli letter) *);
  reads : (read * bool) list (* what it reads, negated or not: selectors and enclosing guards *);
  writes : string option (* the source cell it stores into *);
  outcome : int option (* the outcome it defines *);
  barrier : int; (* the calls before it *)
  idle : bool; (* a window's product on residual labels only *)
}

type run = {
  ops_ : op list;
  creations : (int * string) list;
  calls : string list;
  windows : int;
  products : int;
  idle_fresh :
    int list (* the creations that are prepared qubits on labels the declared symmetry leaves out *);
}

(* Whether label [l] of family [fam] is one that the code's declared symmetry leaves out; [residual] gives the
   first such label of each family that has any. *)
let idle_label ~(residual : (string * int) list) fam l =
  match List.assoc_opt fam residual with Some first -> l >= first | None -> false

(* a resource under its canonical name *)
let data_name f b l = Printf.sprintf "%s[%d][%d]" f b l

(* The letter by which an operation acts on an operand, when it is a measured product or a frame: two such
   operations commute on a resource where their letters are the same (a member of a family merge has its letter
   under a condition, `X if ..`, and commutes as X does). *)
let pauli_letter (o : op) (role : string) : char option =
  if (o.kind = "measure" || o.kind = "frame") && role <> "" then
    match role.[0] with ('X' | 'Y' | 'Z') as c -> Some c | _ -> None
  else None

(* a long list of operands under one digest *)
let brief (parts : string list) =
  if List.length parts <= 16 then String.concat " " parts
  else
    Printf.sprintf "%s .. %d operands {%s}" (List.hd parts) (List.length parts)
      (Digest.to_hex (Digest.string (String.concat " " parts)))
