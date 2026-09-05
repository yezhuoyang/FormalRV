(* ────────────────────────────────────────────────────────────────────────────
   spec_decl — THE AUTHORED PROOF OBLIGATIONS, READ AND NEVER COMPUTED.

   ★★★ THE OWNER'S RULE, VERBATIM: "All proof obligation must be explicit Written
     in QParamSpecSys.  All Machine System parameters used in the proof also
     explicitly Written as well … You must then First parse all these Specs
     before proving then (Bound to the actual system level program in the Same
     file)."

   `Machine_decl` already does this for the MACHINE half — the hardware the
   listing is scheduled on.  This does it for the OBLIGATION half: the bounds a
   `.sysprog` is then CHECKED against.

       spec { runtime_ns_min: 135000, peak_qubits_max: 44 }

   written in the root `.prog`'s preamble, carried by `Prog.header_preamble` into
   the `.qppm`, read back off that text here, and printed into the `.sysprog`
   beside the `machine { … }` block.

   [!!!] THE WHOLE POINT IS THAT THIS COMPILER DOES NOT KNOW THE NUMBERS.  A
     compiler that COMPUTES the bound it is then checked against proves nothing:
     the check would be `x = x` wearing a proof's clothes.  So there is no
     rendering here and no defaulting here — the emitted text IS the source text,
     byte for byte, and a `.prog` that declares no `spec { … }` gets no block
     (and `#sys_resource` then refuses it for declaring no obligations, which is
     the CORRECT outcome for a listing nobody has stated a claim about).

   [!] SHAPE IS VALIDATED, KEY NAMES ARE NOT.  `key: value` with an integer
     value, one `spec { … }` at most, top level only.  The KEY SET lives in
     `FormalRV/QParamSpecSys/Spec.lean` (`specKeys`, and the 18 bound keys
     `<column>_min` / `<column>_max`) and it belongs there: a copy of it in
     OCaml would be a second table to drift against the first, which is the
     exact failure `the-four-layer-location-table-was-stale-in-both-compilers`
     records.  An unknown key therefore reaches Lean, where the checker that
     owns the name refuses it — it is never DROPPED, which is the property that
     matters (cf. the `.qppm` reader's strict top-level arm).

   ⚠ SOURCE FORM = EMITTED FORM, deliberately.  `machine` is authored with `=`
     and rendered with `:` through a rename table in `Rules2.machine_block`;
     that is shipped and works, but it is a table, and a table can drift.  This
     one has none: the author writes the line the artifact carries.
   ──────────────────────────────────────────────────────────────────────────── *)

exception Bad of string

let bad fmt = Printf.ksprintf (fun s -> raise (Bad s)) fmt

let trim = String.trim

let starts_with p s =
  String.length s >= String.length p && String.sub s 0 (String.length p) = p

let ends_with p s =
  let n = String.length s and m = String.length p in
  n >= m && String.sub s (n - m) m = p

(** ★ THE DISCRIMINATOR IS THE BRACE.  A `.prog` also has multi-line SEMANTIC
    spec blocks — `spec shor:` followed by indented propositions — and those are
    a different language read by a different reader (`Prog.spec_blocks`).  One
    character separates them: `spec {` opens a key/value obligation block, `spec
    <name>:` opens a semantic one.  Every site that used to test `spec ` must
    test THIS FIRST, because `spec {` starts with `spec ` too. *)
let is_spec_block (t : string) : bool = starts_with "spec {" (trim t)

(** Parse ONE `spec { … }` line into its `key: value` pairs.  Raises [Bad] on a
    missing brace, a missing `:`, a non-integer value or a repeated key. *)
let parse_line (line : string) : (string * int) list =
  let t = trim line in
  if not (starts_with "spec" t) then bad "not a `spec` line: `%s`" t;
  let after = trim (String.sub t 4 (String.length t - 4)) in
  if not (starts_with "{" after) then bad "`spec`: expected `spec { … }`, got `%s`" t;
  if not (ends_with "}" after) then
    bad "`spec`: the block is not closed on its line — `%s`" t;
  let body = trim (String.sub after 1 (String.length after - 2)) in
  if body = "" then bad "`spec { }` declares no obligation";
  let out =
    String.split_on_char ',' body
    |> List.map trim
    |> List.filter (fun s -> s <> "")
    |> List.map (fun kv ->
         match String.index_opt kv ':' with
         | None -> bad "`spec`: expected `key: value`, got `%s`" kv
         | Some i ->
             let k = trim (String.sub kv 0 i)
             and v = trim (String.sub kv (i + 1) (String.length kv - i - 1)) in
             if k = "" then bad "`spec`: empty key in `%s`" kv;
             let n =
               match int_of_string_opt v with
               | Some n -> n
               | None -> bad "`spec`: `%s` is not an integer (key `%s`)" v k
             in
             if n < 0 then bad "`spec`: `%s` is negative (key `%s`)" v k;
             (k, n))
  in
  if out = [] then bad "`spec { }` declares no obligation";
  List.iter
    (fun (k, _) ->
      if List.length (List.filter (fun (k', _) -> k' = k) out) > 1 then
        bad "`spec`: key `%s` declared twice" k)
    out;
  out

(** THE DECLARATION AS IT SITS IN A FILE, RETURNED AS ITS OWN TEXT.

    ⚠ TOP-LEVEL ONLY (column 0): an indented `spec {` is not a header line.
    ⚠ AT MOST ONE: two would be two answers to "what does this listing claim",
      and picking either is inventing.
    The pairs come back too, but only so a driver can SAY what it carried — the
    text is what is emitted. *)
(** ⚠⚠⚠ SUPERSEDED — AN AUTHORED `spec { … }` BELONGS IN THE `.sysprog`, NOT HERE.

    This module can carry an obligation block from the `.prog` preamble into the listing, and it
    works; it is nevertheless the WRONG mechanism and it now REFUSES rather than compete.

    `bin/main.ml`'s `user_region` / `splice_region` (added by formalrv-bf) preserves a hand-written
    block across regeneration, in the `.sysprog` itself.  That is the mechanism this tree uses for
    `machine { … }`, `spec { … }` and `witness`, and it is the right one for three reasons:

    * A MACHINE IS A PROPERTY OF THE TARGET, NOT OF THE PROGRAM.  The same `.prog` compiles for
      different machines; carrying the machine in the source conflates the two.
    * `witness` MUST be spliced AFTER `params`, because `QParamSys/Parser.lean` validates each
      binding against `st.params` as it reads.  A PREAMBLE carrier cannot express "after params" at
      all, so this route could never carry the one declaration that matters most.
    * The owner's rule is that the machine parameters and the obligations "belong to QParamSpecSys"
      — i.e. they live in the artifact that layer reads.

    ⚠ THE REAL HAZARD IS TWO PRODUCERS, NOT ONE WRONG ONE.  With both routes live, an author who
    writes the block in the `.prog` AND in the `.sysprog` gets one of them silently and no error
    anywhere — the exact shape (`code surface d=3` in sixteen artifacts and in no source; two
    definitions of the magic bank differing by 89x) this compiler's comments already record twice.
    So this refuses, by name, and points at the mechanism that should be used. *)
let of_lines (lines : string list) : (string * (string * int) list) option =
  let is_block l =
    let n = String.length l in
    let l = if n > 0 && Char.code l.[n - 1] = 13 then String.sub l 0 (n - 1) else l in
    starts_with "spec {" l
  in
  if List.exists is_block lines then
    bad
      "a `spec { … }` obligation block does not belong in a `.prog`: it is a property of the        LISTING and of the machine it is compiled for, not of the program.  Write it in the        `.sysprog` instead, where `splice_region` preserves it across regeneration and where        QParamSpecSys reads it.  (Carrying it from here would make two producers for one value.)"
  else None

let _superseded_of_lines (lines : string list) : (string * (string * int) list) option =
  let hits =
    List.filter_map
      (fun l ->
        let l =
          if l <> "" && l.[String.length l - 1] = '\r'
          then String.sub l 0 (String.length l - 1) else l
        in
        if starts_with "spec {" l then Some l else None)
      lines
  in
  match hits with
  | [] -> None
  | [ l ] -> Some (trim l, parse_line l)
  | _ ->
      bad "%d `spec { … }` declarations; a listing states ONE set of obligations"
        (List.length hits)

let of_text (txt : string) : (string * (string * int) list) option =
  of_lines (String.split_on_char '\n' txt)

(** Pretty, for a driver that wants to SAY which obligations it carried — a
    claim nobody prints is a claim nobody checks. *)
let pretty (kvs : (string * int) list) : string =
  String.concat " " (List.map (fun (k, v) -> Printf.sprintf "%s=%d" k v) kvs)
