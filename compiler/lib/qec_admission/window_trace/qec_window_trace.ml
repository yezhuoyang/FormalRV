(* The windowed stage of a gadget against the serial stage it was lowered from (the `surgery-windows` pass,
   Surgery_windows_pass, is not trusted: this check reads its output, not its plan).

   The surgery certificate (Qec_surgery_certificate) says that every window measures the products its statement
   lists. It does not say that those are the products of the loop the window replaced, each once, nor that a
   later statement reads the bit of the product it read before. This check does, gadget by gadget, at the logical
   level: both stages of a gadget are run as lists of logical operations with every loop expanded (a gadget gets
   windows only in loops of literal bounds), and the two lists must be the same up to the order of operations
   that share nothing.

   A logical operation is a measurement of a Pauli product (a serial merge, one product of a window, a logical
   readout), a preparation, a magic state, a Pauli frame update or a store into a source record; the statements
   that only realize one (physical ancilla, extraction rounds, decodes, splits) are not operations. What an
   operation acts on are resources: a logical qubit of a data block, a logical qubit of a fresh LogicalAncilla
   block, the outcome of a measurement, a cell of a source record. Two operations that share no resource
   commute, so two lists are the same program when, for every resource, the operations on it are the same
   in the same order (the projections of a trace determine it). That is what is compared.

   Two measured products and frames also commute when each acts by one and the same Pauli letter on every
   resource they share (two X products on one qubit, an X frame behind an X product). So on a resource the
   order is compared between runs only: a run is the operations that follow one another on it with one letter,
   and two stages agree on it when they have the same runs in the same order, each the same operations in any
   order. Two operations that do not commute meet on a resource where they are not in one run, so their order
   is still compared there.

   Names that the two stages do not share are made canonical first:
   - a fresh LogicalAncilla block (the pass moves port blocks into a band of its own) is named by how it was
     created and by the operations that pair a block of its band with a data qubit: their letters, the data
     qubit, and the operations before the run they are in on that qubit; then, while that tells more blocks
     apart, by the operations it shares with other fresh blocks under their names.  Blocks left with one name
     are numbered in the order they are created.
   - an outcome is named by a resource its measurement acts on (a fresh block's qubit when it has one, else the
     least) and the measurement's place there: the operations before its run, and how many of its kind and
     letter came before it in the run.  A read is resolved to the measurement that wrote the bits it reads (a
     serial merge's outcome is its last two record bits, a window's product j is bit j of its outcome band).
   The names decide only whether two stages are found the same: under any names that are unique in a stage, equal
   runs on every resource give a renaming of fresh blocks and outcomes that carries one stage to the other.

   A family merge (`* PROD j .. if MASK`) is one measurement: its fixed factors, and every member of its range
   under the letter `X if MASK at j`, the mask as text (a table of the program's input is not known here, and
   a letter under a condition commutes as the letter does). A loop of at most one trip on such a mask
   (`for g < MASK % 2`) is its body under that condition.

   A product whose factors all carry one record selector (`Z[..]^c[..]`: measured when the record is 1, the
   identity when it is 0) is the product under that record as a condition, as a merge under `when c[..]:` is.
   Two things about fresh blocks under conditions follow from what a condition means, and are applied to both
   stages before they are compared:
   - a block may be created under a guard when every operation on it is under that guard; whether its creation is
     under the guard is not compared (a block created and never used is nothing);
   - a block prepared in a product state (`prepare |+> -> LogicalAncilla[..)`) is as many qubits as it has labels,
     each prepared alone: a qubit that an operation names is a creation of its own, and one that none names is
     not compared (a pass may make the fresh qubits of several trips labels of one block);
   - a measurement on qubits of fresh blocks alone is under every condition that all the other operations on
     those qubits are under, when every reader of its outcome is under them too: where one of them fails, the
     qubits are as they were created, nothing else is acted on and nothing reads the outcome.
   So a fix-up written `when c: { x in |+>; M(P1 Z_x); M(X_x P2); M(Z_x); frames }` and the same with x created
   and read out outside the condition and the two products under the selector c are one list of operations.

   A window's products act at once, so they must share no operand. A product on labels the code's declared
   symmetry leaves out (the residual rows a window of such a code also measures) is left out of the comparison,
   and any other operation on such a label is refused. A call is a barrier: no operation moves across it, and
   the calls of the two stages must agree in name and in the arguments before the frame bases. `rv_database` is
   read as 0, which is checked on the calls of the file. A statement this check does not model, a loop bound or
   an operand that is not a literal after expansion, or a record band it cannot resolve the same way in both
   stages, refuses the gadget: nothing is passed by default. *)

open Gexpr
open Qec_ast
open Qec_shift
open Logical_operation

type verdict = {
  unit_name : string;
  serial_ops : int;
  windowed_ops : int;
  windows_ : int;
  products_ : int;
  resources : int;
  result : (unit, string) result;
}

(* the labels a code's declared symmetry leaves out, per family of the program *)
let residual_of (f : qec_file) : (string * int) list =
  List.filter_map
    (function
      | FFam (code, _, fam) ->
          List.find_map
            (function
              | SSym y when String.lowercase_ascii y.ycode = String.lowercase_ascii code ->
                  Some (fam, y.ystride * y.yorder)
              | _ -> None)
            f.fsurgery
      | FIdx _ -> None)
    f.prog_formals

(* every call passes the data base through, or 0, and the program passes 0 *)
let database_zero (f : qec_file) : bool =
  let pos = Hashtbl.create 64 in
  List.iter
    (fun (g : gadget) ->
      let names = List.filter_map (function FIdx x -> Some x | _ -> None) g.gformals in
      List.iteri (fun i x -> if x = data_base_formal then Hashtbl.replace pos g.gname i) names)
    f.gadgets;
  let ok = ref true in
  let rec walk inside (p : prog) =
    match p with
    | Call (n, args) -> (
        match Hashtbl.find_opt pos n with
        | Some i -> (
            match Option.map fold (List.nth_opt args i) with
            | Some (Lit 0) -> ()
            | Some (Var v) when inside && v = data_base_formal -> ()
            | _ -> ok := false)
        | None -> ())
    | Seq (a, b) ->
        walk inside a;
        walk inside b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk inside b
    | Skip | Stmt _ -> ()
  in
  walk false f.body;
  List.iter (fun (g : gadget) -> walk true g.gbody) f.gadgets;
  !ok

let rec has_window (p : prog) : bool =
  match p with
  | Stmt (Surgery _) -> true
  | Seq (a, b) -> has_window a || has_window b
  | ForRange (_, _, _, b) | Guard (_, b) -> has_window b
  | Skip | Stmt _ | Call _ -> false

(* a serial operation on a residual label, or a windowed one outside a window's idle products *)
let residual_operation ~(residual : (string * int) list) (r : run) : string option =
  let idle_label = idle_label ~residual in
  List.find_map
    (fun o ->
      if o.idle then None
      else
        List.find_map
          (fun (x, _) ->
            match x with
            | (OData (f, b, l) | OOuter (f, b, l)) when idle_label f l ->
                Some (Printf.sprintf "%s on %s[%d][%d]" o.kind f b l)
            | OFresh (_, _, l) when idle_label (areg_pretty ALogical) l ->
                Some (Printf.sprintf "%s on label %d of a fresh block" o.kind l)
            | OFresh (c, _, _) when List.mem c r.idle_fresh ->
                Some (Printf.sprintf "%s on a residual label of a prepared block" o.kind)
            | _ -> None)
          o.ops)
    r.ops_

let compare_bodies ?frame_bases ~(residual : (string * int) list) ~(name : string) (serial : prog)
    (windowed : prog) : verdict =
  let blank =
    {
      unit_name = name;
      serial_ops = 0;
      windowed_ops = 0;
      windows_ = 0;
      products_ = 0;
      resources = 0;
      result = Ok ();
    }
  in
  let bases side = Option.map (fun f -> f side) frame_bases in
  (* one stage at a time: the serial stage's operations are dropped once its histories are built (a table write of
     1,024 words is four million operations a stage) *)
  let stage side body =
    let r = Operation_trace.enumerate ?frame_bases:(bases side) ~residual body in
    let ops = List.length (List.filter (fun o -> not o.idle) r.ops_) in
    ( ops,
      r.calls,
      r.windows,
      r.products,
      residual_operation ~residual r,
      try Ok (Resource_histories.histories r) with Unsupported m -> Error m )
  in
  match stage `Serial serial with
  | exception Unsupported m -> { blank with result = Error ("not compared: " ^ m) }
  | serial_ops, s_calls, _, _, s_residual, hs -> (
      match stage `Windowed windowed with
      | exception Unsupported m -> { blank with result = Error ("not compared: " ^ m) }
      | windowed_ops, w_calls, windows_, products_, w_residual, hw -> (
          let counted = { blank with serial_ops; windowed_ops; windows_; products_ } in
          match (s_residual, w_residual) with
          | Some m, _ -> { counted with result = Error ("the serial stage acts on a residual label: " ^ m) }
          | None, Some m ->
              {
                counted with
                result =
                  Error ("the windowed stage acts on a residual label outside a window's own rows: " ^ m);
              }
          | None, None -> (
              if s_calls <> w_calls then
                {
                  counted with
                  result =
                    Error
                      (Printf.sprintf "the calls differ (%d and %d)" (List.length s_calls)
                         (List.length w_calls));
                }
              else
                match (hs, hw) with
                | Error m, _ | _, Error m -> { counted with result = Error ("not compared: " ^ m) }
                | Ok hs, Ok hw ->
                    let keys h = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) h []) in
                    let ks = keys hs and kw = keys hw in
                    (* the runs of a resource in order, each run's operations sorted *)
                    let runs h k =
                      List.rev_map
                        (fun (l, items) -> (l, List.sort compare items))
                        (Option.value ~default:[] (Hashtbl.find_opt h k))
                    in
                    let differ =
                      List.find_map
                        (fun k ->
                          let a = runs hs k and b = runs hw k in
                          if a = b then None
                          else
                            let flat = List.concat_map snd in
                            let rec first i = function
                              | x :: xs, y :: ys ->
                                  if x = y then first (i + 1) (xs, ys)
                                  else
                                    Printf.sprintf
                                      "operation %d is `%s` in the serial stage and `%s` in the windowed one"
                                      i x y
                              | x :: _, [] ->
                                  Printf.sprintf "operation %d, `%s`, is missing in the windowed stage" i x
                              | [], y :: _ ->
                                  Printf.sprintf "operation %d, `%s`, is not in the serial stage" i y
                              | [], [] ->
                                  "the same operations in other runs: an operation between two of one letter"
                            in
                            Some (Printf.sprintf "on %s: %s" k (first 0 (flat a, flat b))))
                        (List.sort_uniq compare (ks @ kw))
                    in
                    {
                      counted with
                      resources = List.length ks;
                      result = (match differ with Some m -> Error m | None -> Ok ());
                    })))

(** Every gadget of [windowed] that holds a window, and the program body if it does, against the gadget of
    that name in [serial]. The serial file is the same source lowered with the same options less the window
    pass. *)
let compare_files ~(serial : qec_file) ~(windowed : qec_file) : (verdict list, string) result =
  if not (database_zero serial && database_zero windowed) then
    Error "a call passes a data base other than its own or 0"
  else
    let residual = residual_of windowed in
    (* the positions of a gadget's frame bases among its formals: a call's arguments there are where its callee's
       bands start, which a callee with windows moves *)
    let bases (f : qec_file) =
      let t = Hashtbl.create 64 in
      List.iter
        (fun (g : gadget) ->
          Hashtbl.replace t g.gname
            (List.concat
               (List.mapi
                  (fun i -> function
                    | FIdx x
                      when List.mem x [ anc_base_formal; lanc_base_formal; syn_base_formal; rec_base_formal ]
                      ->
                        [ i ]
                    | _ -> [])
                  g.gformals)))
        f.gadgets;
      Hashtbl.find_opt t
    in
    let serial_bases = bases serial and windowed_bases = bases windowed in
    let frame_bases = function `Serial -> serial_bases | `Windowed -> windowed_bases in
    let body name =
      if name = "program" then Some serial.body
      else Option.map (fun (g : gadget) -> g.gbody) (find_gadget serial name)
    in
    let one name w =
      match body name with
      | None ->
          {
            unit_name = name;
            serial_ops = 0;
            windowed_ops = 0;
            windows_ = 0;
            products_ = 0;
            resources = 0;
            result = Error "no gadget of this name in the serial stage";
          }
      | Some s -> compare_bodies ~frame_bases ~residual ~name s w
    in
    Ok
      (List.filter_map
         (fun (g : gadget) -> if has_window g.gbody then Some (one g.gname g.gbody) else None)
         windowed.gadgets
      @ if has_window windowed.body then [ one "program" windowed.body ] else [])
