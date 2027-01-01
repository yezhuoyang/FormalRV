(* The .sysprog tree, one operation or statement as its lines of text. *)

open Gexpr
open Sys_ast

(* Printing. *)

let indent n = String.make (2 * n) ' '

(* Run-length shorthand for an operand list.

   A maximal run of consecutive indices in one register collapses to `reg[lo:hi]`,
   inclusive at both ends.  `data[dbase], data[dbase + 1], data[dbase + 2]` becomes
   `data[dbase:dbase + 2]`.

   Runs, not spans, and an example shows why.  The line

       route ancilla[1], data[dbase], data[dbase + 1], data[dbase + 3], data[dbase + 4]

   has support {0,1,3,4} - qubit 2 is absent, because that check's support is
   `X[0]X[1]X[3]X[4]`.  Collapsing it to `data[dbase: dbase + 4]` would put qubit 2
   into a stabiliser that does not contain it, which is a different operator.  So
   this collapses `{0,1}` and `{3,4}` separately and leaves the gap visible.

   The run is detected symbolically: two indices are consecutive when their folded
     forms differ by exactly the literal 1, so `dbase + 3` and `dbase + 4` join even
     though neither is a number. *)

(** No wrapper brackets. `[` and `]` mean indexing and nothing else, so `H a[abase]` rather than `H
    [a[abase]]`: the second form has two bracket meanings one character apart, and a reader has to know which
    is which. *)
let idx_succ (a : idx) (b : idx) : bool =
  (* `b = a + 1`, after folding.  Compares the shapes, since neither need be a
     literal: `(x + 3) + 1` folds to `x + 4`, which is `b` syntactically. *)
  fold (Add (a, Lit 1)) = fold b

let site_list_pretty ?relative (sts : site list) : string =
  let rec runs acc cur = function
    | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
    | st :: rest -> (
        match cur with
        (* A site that is already a block never joins a run.  Merging `ancilla[9:80]` with a
           neighbouring `ancilla[81]` would print `ancilla[9:81]` and silently widen the claim;
           the run-collapse exists to shorten a list of single qubits. *)
        (* And never across two different Paulis.  `Z data[0..8]` beside `X data[9..17]` is a
           mixed product — the corpus has them — and merging the runs would print
           `data[0:17]`, which names no axis at all and so can express neither factor.  Same axis
           on adjacent patches does
           merge, and that is exact: `Z[a] Z[b]` on adjacent blocks is `Z data[a..b]`. *)
        | (prev : site) :: _
          when prev.sreg = st.sreg && prev.shi = None && st.shi = None && prev.spauli = st.spauli
               && idx_succ prev.sidx st.sidx ->
            runs acc (st :: cur) rest
        | [] -> runs acc [ st ] rest
        | _ -> runs (List.rev cur :: acc) [ st ] rest)
  in
  let show (run : site list) : string =
    match run with
    | [] -> ""
    | [ st ] -> site_pretty ?relative st
    | st :: _ ->
        let last = List.nth run (List.length run - 1) in
        let ax = match st.spauli with None -> "" | Some p -> paxis_pretty p ^ " " in
        let show = index_pretty (relative_quantum relative st.sreg) in
        Printf.sprintf "%s%s[%s:%s]" ax (reg_pretty st.sreg) (show st.sidx) (show last.sidx)
  in
  String.concat ", " (List.map show (runs [] [] sts))

let op_line ?relative (o : op) : string =
  let b = Buffer.create 96 in
  Buffer.add_string b (Printf.sprintf "@%s ns " (pp (fold_pr o.at)));
  (* The arrow always points right, so a read's source goes on the left - before the
     instruction it feeds.  Writing `decode_syndrome rounds=3 c[0:3] ->` would leave
     the arrow pointing at nothing; `c[0:3] -> decode_syndrome rounds=3` is the
     reading that makes left is the source, right is the destination true of every
     line in the listing - a measurement's `data[0] -> c[0:1]` and a decoder's
     alike. *)
  if o.reads <> [] then
    Buffer.add_string b (" " ^ String.concat ", " (List.map (band_pretty ?relative) o.reads) ^ " ->");
  (* **An instruction that burns a workspace puts its result on the left.**
       `@194625 ns  ancilla[218:226] request_magic  state=|T> with ancilla[X:Y]`:
       `ancilla[X:Y]` is the ancilla qubits used in magic state cultivation or distillation,
        `ancilla[218:226]` is where the result is stored.
     The prefix position is only for an instruction with a `work` list, and that is what
       keeps the reading in `op_line`'s own note above true — left is the source, right is
       the destination — while still letting a distillation name two operand lists without
       either one being guessed from position alone.  No other instruction has it. *)
  if o.work <> [] && o.sites <> [] then Buffer.add_string b (" " ^ site_list_pretty ?relative o.sites);
  Buffer.add_string b (Printf.sprintf " %s" (opkind_pretty o.kind));
  (* The flag `patch` of a request or a release of a logical block, which is maintained while allocated:
     its site carries an axis (a site of a request carries none otherwise). *)
  let o =
    match (o.kind, o.sites) with
    | (RequestAncilla _ | ReleaseAncilla _), [ ({ spauli = Some _; _ } as s) ] ->
        Buffer.add_string b "  patch";
        { o with sites = [ { s with spauli = None } ] }
    | _ -> o
  in
  (* `consumes` is not printed.  It would say nothing the operand list does not: a
     `measure` consumes what it measures, and every virtual resource is
     single-assignment, so nothing is ever handed back.  The internal `consumes`
     field stays - `check_requests` and `check_declared` count a consumed site as a
     use, and dropping that would let a listing measure a qubit it never requested. *)
  (* A request names every qubit it claims: `request_ancilla count=9` is written
     with `ancilla[0:8]`, not `ancilla[0]`.

     And it is not only a spelling.  `count=9 ancilla[0]` names one site, so the
       eight qubits `1..8` would appear in no operand list anywhere in the listing — the
       claim on them would live only inside the `count=` field.  `check_requests`
       expands the count, but
       the artifact must say it too, or a reader — and any checker that walks operands
       rather than opcodes — sees a one-qubit request followed by uses of eight qubits
       nothing asked for.

     The range is `base .. base + count - 1`, the same `[lo:hi]` reading as every
       other bracket pair on every other line (see `band_pretty`).  A `count=1`
       request prints the bare index, because that is the same range. *)
  (* The extent is on the site (`site_block`), so this prints it like any other operand
     list — see the note on `type site`. *)
  if o.sites <> [] && o.work = [] then Buffer.add_string b ("  " ^ site_list_pretty ?relative o.sites);
  (* The workspace, last, behind `with` — what the production consumed to make the result. *)
  if o.work <> [] then Buffer.add_string b ("  with " ^ site_list_pretty ?relative o.work);
  if o.writes <> [] then
    Buffer.add_string b ("  -> " ^ String.concat ", " (List.map (band_pretty ?relative) o.writes));
  Buffer.contents b

(* `record-cases` (Sysc_record_cases): a case whose selector is a fresh `rv_rcase<n>` and whose arms 1 and 0 are a
   guard and the negated guard on one band prints as `case record <band>:`, the VM's record case *)
let record_case ?relative (sel : idx) (arms : (int * prog) list) : string option =
  let rec first_guard = function
    | Guard (bs, _) | GuardNot (bs, _) -> Some bs
    | Seq (a, b) -> ( match first_guard a with Some bs -> Some bs | None -> first_guard b)
    | _ -> None
  in
  match (sel, arms) with
  | Var v, [ (1, a); (0, b) ] when String.length v > 8 && String.sub v 0 8 = "rv_rcase" -> (
      match (first_guard a, first_guard b) with
      | Some ba, Some bb when ba = bb -> Some (String.concat ", " (List.map (band_pretty ?relative) ba))
      | _ -> None)
  | _ -> None

let rec prog_lines ?relative (ind : int) (p : prog) : string list =
  (* Explicit pending scopes preserve indentation and instruction order without
     repeatedly copying the prefix of a large, left-associated sequence. *)
  let rec walk pending result =
    match pending with
    | [] -> List.rev result
    | (ind, Skip) :: rest -> walk rest ((indent ind ^ "skip") :: result)
    | (ind, Op o) :: rest -> walk rest ((indent ind ^ op_line ?relative o) :: result)
    | (ind, Seq (a, b)) :: rest -> walk ((ind, a) :: (ind, b) :: rest) result
    | (ind, ForRange (v, lo, hi, per, b)) :: rest ->
        let line =
          indent ind
          ^ Printf.sprintf "for %s <= %s < %s %s %s ns:"
              (pp (fold_pr lo))
              v
              (pp (fold_pr hi))
              (if declared_step v per then "step" else "every")
              (pp (fold_pr per))
        in
        walk ((ind + 1, b) :: rest) (line :: result)
    | (ind, Case (sel, arms)) :: rest ->
        let arm_lines =
          List.concat_map
            (fun (k, b) -> (indent (ind + 1) ^ string_of_int k ^ ":") :: prog_lines ?relative (ind + 2) b)
            arms
        in
        let head =
          match record_case ?relative sel arms with
          | Some bands -> "case record " ^ bands ^ ":"
          | None -> "case " ^ pp (fold_pr sel) ^ ":"
        in
        walk rest (List.rev_append arm_lines ((indent ind ^ head) :: result))
    (* The guard is a block, in the `.qec`'s own spelling one layer up.  Its
     bands print exactly as a `pauli_frame_update`'s `reads` do, so a reader sees
     the same record in the same form whether it gates one op or five. *)
    | (ind, Guard (bs, b)) :: rest ->
        let line = indent ind ^ "when " ^ String.concat ", " (List.map (band_pretty ?relative) bs) ^ ":" in
        walk ((ind + 1, b) :: rest) (line :: result)
    (* the outcome-0 branch: every band negated, with the `.qec`'s `¬` *)
    | (ind, GuardNot (bs, b)) :: rest ->
        let line =
          indent ind ^ "when "
          ^ String.concat ", " (List.map (fun x -> "\xc2\xac" ^ band_pretty ?relative x) bs)
          ^ ":"
        in
        walk ((ind + 1, b) :: rest) (line :: result)
    (* One line, whatever the callee holds.  Flat, `primer` is of order 10^5
     lines; the extraction circuit is written once and every `extract` in the
     source is a single call. *)
    | (ind, Call (nm, args, at)) :: rest ->
        let shown_args =
          match relative with
          | None -> List.map (fun e -> pp (fold_pr e)) args
          | Some (qbase, sbase) ->
              (* a contact round (`contact-rounds`) also names its cat qubits, an ancilla base *)
              let bases =
                match extraction_role nm with
                | Some RAncPatch -> [ Some qbase; Some qbase; Some sbase; Some qbase ]
                | Some RData -> [ None; Some qbase; Some sbase; Some qbase ]
                | _ -> invalid_arg "relative operand printer: unsupported callee"
              in
              if List.length args <> 3 && List.length args <> 4 then
                invalid_arg "relative operand printer: call arity";
              let bases = List.filteri (fun i _ -> i < List.length args) bases in
              List.map2 index_pretty bases args
        in
        let line =
          indent ind
          (* The direction survives to the physical layer.  `uncompute g` is a
           `.prog` primitive, so every layer below it must say so rather than drop
           it: a listing that prints `call g(...)` for a backwards run is a listing
           of a different program. *)
          ^ Printf.sprintf "@%s ns  call %s"
              (pp (fold_pr at))
              (Qec_ast.call_pretty nm (String.concat ", " shown_args))
        in
        walk rest (line :: result)
  in
  walk [ (ind, p) ] []
