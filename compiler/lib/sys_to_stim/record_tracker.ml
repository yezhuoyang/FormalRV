(* Measurement records of a Clifford circuit simulated without noise, and the parities among them that
   are constant (docs/design/STIM_LER_EXPORT.md, section 6).

   The tableau is Sysc_stab's, with signs affine in outcome variables. Every record has an expression
   in the free variables: a random outcome is a fresh variable, a deterministic outcome the affine form
   the tableau gives. A reset is a Z measurement whose outcome is internal (not a record) followed by X
   conditioned on it. A set of records is a detector when the xor of their expressions is constant;
   [constant] decides it, so a detector the exporter declares is checked, not assumed. A record whose
   expression lies in the span of the earlier records' expressions (Gaussian elimination over GF(2),
   pivoting on the largest variable) closes one more detector; their number is the dimension of the
   detector space, which tells whether the declared detectors are complete.

   A logical operator can be flipped by a hidden random bit ([inject]); a detector then never mentions
   the logical, and [observable] requires a set of records to read exactly that bit.

   Entry points: [create], [reset], [gate1], [gate2], [measure], [herald], [apply_if], [inject],
   [constant], [observable]. *)

module S = Sysc_stab

exception Not_deterministic of string

type t = {
  tab : S.t;
  mutable records : int;
  rec_var : (int, int) Hashtbl.t;      (* record -> variable whose expression is the record's *)
  free_expr : (int, S.aff) Hashtbl.t;  (* variable -> expression in the free variables *)
  internal : (int, unit) Hashtbl.t;    (* reset outcomes and injected logical bits *)
  basis : (int, int list) Hashtbl.t;   (* pivot variable -> a reduced record expression (sorted) *)
  combo : (int, int list) Hashtbl.t;   (* pivot variable -> the records whose expressions add up to that row *)
  span_detectors : (int, int list) Hashtbl.t;
      (* a record in the span of the earlier ones -> the records (itself included) whose parity is constant *)
  mutable deterministic : int;
  in_span_records : (int, unit) Hashtbl.t;  (* records whose expression was in the span of earlier ones *)
}

let create n = {
  tab = S.create n; records = 0; rec_var = Hashtbl.create 4096; free_expr = Hashtbl.create 4096;
  internal = Hashtbl.create 1024; basis = Hashtbl.create 4096; deterministic = 0;
  in_span_records = Hashtbl.create 4096; combo = Hashtbl.create 4096; span_detectors = Hashtbl.create 4096 }

let free_of t (a : S.aff) : S.aff =
  List.fold_left (fun acc v -> match Hashtbl.find_opt t.free_expr v with
    | Some e -> S.axor acc e
    | None -> invalid_arg "Record_tracker: a variable without an expression") (S.aconst a.c) a.vs

let fresh_since before (a : S.aff) = List.filter (fun v -> v >= before) a.vs

let xor_lists a b =
  let t = Hashtbl.create 16 in
  List.iter (fun r -> Hashtbl.replace t r (not (Option.value ~default:false (Hashtbl.find_opt t r)))) (a @ b);
  List.sort compare (Hashtbl.fold (fun r odd acc -> if odd then r :: acc else acc) t [])

(* Insert record [m]'s expression into the span of the earlier ones; true when it was already in it, and then
   the records whose expressions cancel with it are its span detector. *)
let in_span t ?(record = -1) (vs : int list) : bool =
  let rec reduce vs combo = match List.rev vs with
    | [] ->
        if record >= 0 then Hashtbl.replace t.span_detectors record (xor_lists combo [ record ]);
        true
    | pivot :: _ -> (match Hashtbl.find_opt t.basis pivot with
        | Some row -> reduce (S.axor { S.c = false; vs } { S.c = false; vs = row }).vs
                        (xor_lists combo (Option.value ~default:[] (Hashtbl.find_opt t.combo pivot)))
        | None ->
            Hashtbl.replace t.basis pivot vs;
            Hashtbl.replace t.combo pivot (xor_lists combo (if record >= 0 then [ record ] else []));
            false) in
  reduce vs []

let reset t q =
  let before = t.tab.next_var in
  let a = S.measure t.tab [ (q, Code.PZ) ] in
  List.iter (fun v -> Hashtbl.replace t.internal v (); Hashtbl.replace t.free_expr v (S.avar v)) (fresh_since before a);
  S.apply_pauli_if t.tab q Code.PX a

let gate1 t g q = S.gate1 t.tab g q
let gate2 t g a b = S.gate2 t.tab g a b

(* A measurement of qubit [q] in basis [letter]; the new record's index. *)
let measure t (letter : Code.pauli) q : int =
  let before = t.tab.next_var in
  let a = S.measure t.tab [ (q, letter) ] in
  let m = t.records in
  t.records <- m + 1;
  let e = match fresh_since before a with
    | [ v ] -> Hashtbl.replace t.free_expr v (S.avar v); Hashtbl.replace t.rec_var m v; S.avar v
    | [] ->
        let v = S.fresh_var t.tab in
        let e = free_of t a in
        Hashtbl.replace t.free_expr v e; Hashtbl.replace t.rec_var m v; e
    | _ -> invalid_arg "Record_tracker.measure: more than one fresh variable" in
  if in_span t ~record:m e.vs then (t.deterministic <- t.deterministic + 1; Hashtbl.replace t.in_span_records m ());
  m

(* A heralded erasure writes a record that is 0 without noise. *)
let herald t =
  let m = t.records in
  t.records <- m + 1;
  let v = S.fresh_var t.tab in
  Hashtbl.replace t.free_expr v (S.aconst false); Hashtbl.replace t.rec_var m v

let expression t (records : int list) : S.aff =
  List.fold_left (fun acc m -> match Hashtbl.find_opt t.rec_var m with
    | Some v -> S.axor acc (Hashtbl.find t.free_expr v)
    | None -> invalid_arg "Record_tracker: an unknown record") (S.aconst false) records

let form_of_records t ~negated (records : int list) : S.aff =
  List.fold_left (fun acc m -> S.axor acc (S.avar (Hashtbl.find t.rec_var m))) (S.aconst negated) records

(* A Pauli on [q] applied when the parity of [records] (xor 1 when [negated]) is 1. *)
let apply_if t q (letter : Code.pauli) ~negated records =
  S.apply_pauli_if t.tab q letter (form_of_records t ~negated records)

let inject t (sites : (int * Code.pauli) list) : int =
  let u = S.fresh_var t.tab in
  Hashtbl.replace t.internal u ();
  Hashtbl.replace t.free_expr u (S.avar u);
  List.iter (fun (q, l) -> S.apply_pauli_if t.tab q l (S.avar u)) sites;
  u

(* Whether the parity of [records] is constant without noise. *)
let constant t (records : int list) : bool = (expression t records).vs = []

(* The parity of [records] without noise: constant apart from the hidden bit [logical], which it must
   read exactly, or Not_deterministic. *)
let observable t ?logical (records : int list) : bool =
  let e = expression t records in
  let expected = match logical with Some u -> [ u ] | None -> [] in
  if e.vs <> expected then
    raise (Not_deterministic (Printf.sprintf
      "the parity of %d records depends on %d random outcomes%s" (List.length records) (List.length e.vs)
      (match logical with
       | Some u -> if List.mem u e.vs then " besides the logical" else " and does not read the logical"
       | None -> "")));
  e.c
