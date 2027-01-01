(* Pauli operators on the qubits of a block: letters, support, reading and printing. *)

type pauli = PX | PY | PZ

let pauli_pretty = function PX -> "X" | PY -> "Y" | PZ -> "Z"
let pauli_of_char = function 'X' -> Some PX | 'Y' -> Some PY | 'Z' -> Some PZ | _ -> None

(** One signed Pauli row of a declaration: a stabiliser generator or a logical representative, written
    `-X[0]Z[1]Y[2]`. `sites` lists `(data qubit, letter)` in the written order; `negative` is the row's sign.
    A CSS row is the special case in which every letter agrees (`uniform`); nothing below assumes it. The sign
    is part of the code: the codespace is the `-1` eigenspace of a negative row, and its extraction prepares
    the syndrome ancilla in the opposite eigenstate so that the measured observable is the signed row. *)
type oper = { negative : bool; sites : (int * pauli) list }

(** The data qubits a row acts on, in the written order. *)
let support (o : oper) : int list = List.map fst o.sites

(** A positive row with one letter on every site — every row the CSS-only frontend could express. *)
let uniform (k : pauli) (supp : int list) : oper =
  { negative = false; sites = List.map (fun q -> (q, k)) supp }

(** `Some k` when the row is nonempty and every site carries the letter [k]. A consumer that needs a CSS row —
    the transversal readout, the CSS encoder — asks this and refuses by name on `None`; it does not pick a
    letter. *)
let uniform_kind (o : oper) : pauli option =
  match o.sites with
  | [] -> None
  | (_, k) :: rest -> if List.for_all (fun (_, k') -> k' = k) rest then Some k else None

let letter_at (o : oper) (q : int) : pauli option = List.assoc_opt q o.sites

let oper_pretty (o : oper) : string =
  (if o.negative then "-" else "")
  ^ String.concat "" (List.map (fun (q, p) -> Printf.sprintf "%s[%d]" (pauli_pretty p) q) o.sites)

(** Read a row as `oper_pretty` writes it: an optional sign, then `<L>[<q>]` factors. The one grammar for
    `.qec` and `.qppm` `codes:` rows, so the Lean readers (`Compile/ArtifactRead`) and this agree on every
    byte. *)
let oper_parse (s : string) : (oper, string) result =
  let s = String.trim s in
  let n = String.length s in
  let negative, i0 = if n > 0 && s.[0] = '-' then (true, 1) else (false, 0) in
  let rec go i acc =
    if i >= n then if acc = [] then Error "empty Pauli row" else Ok (List.rev acc)
    else
      match pauli_of_char s.[i] with
      | None -> Error (Printf.sprintf "expected a Pauli letter at `%s`" (String.sub s i (n - i)))
      | Some p -> (
          if i + 1 >= n || s.[i + 1] <> '[' then Error "expected `[` after the Pauli letter"
          else
            match String.index_from_opt s (i + 2) ']' with
            | None -> Error "unterminated `[` in a Pauli row"
            | Some j -> (
                match int_of_string_opt (String.trim (String.sub s (i + 2) (j - i - 2))) with
                | None -> Error "expected a data-qubit index inside `[...]`"
                | Some q -> go (j + 1) ((q, p) :: acc)))
  in
  match go i0 [] with Ok sites -> Ok { negative; sites } | Error e -> Error e

(** A row from a letter string such as `"XZZXI"`: letter `i` acts on data qubit `i`, `I` is absent. For
    writing small codes in this file. *)
let oper_of_word ?(negative = false) (w : string) : oper =
  let sites = ref [] in
  String.iteri (fun q c -> match pauli_of_char c with Some p -> sites := (q, p) :: !sites | None -> ()) w;
  { negative; sites = List.rev !sites }
