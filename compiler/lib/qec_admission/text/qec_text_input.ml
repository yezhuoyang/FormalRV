(** Strict text entry for declared-code extraction and canonical product surgery. This reader never invokes R1
    or selects a replacement code. Unsupported constructs are errors, including constructs whose hidden
    binding metadata cannot yet be reconstructed. *)

open Qec_ast
module P = Qppm_parse
open Qec_text_operands
open Qec_text_surgery
open Qec_text_statements

(* The same codes-section reader serves complete QEC files and external catalogs.
   Keep canonical templates separate: a catalog must not silently discard them. *)
let code_declarations rows =
  let surgery = ref [] in
  let rows =
    match rows with
    | [] -> []
    | r0 :: _ ->
        let ind0 = r0.P.ind in
        let rec sep keep = function
          | [] -> List.rev keep
          | (c : P.line) :: cs when c.ind = ind0 && prefix "symmetry " c.txt ->
              surgery := at c (fun () -> symmetry_decl c.txt) :: !surgery;
              sep keep cs
          | (c : P.line) :: cs
            when c.ind = ind0 && (prefix "part " c.txt || prefix "system " c.txt || prefix "cat " c.txt) ->
              let rec take acc = function
                | (d : P.line) :: ds when d.ind > ind0 -> take (d :: acc) ds
                | ds -> (List.rev acc, ds)
              in
              let body, more = take [] cs in
              let syms = List.filter_map (function SSym y -> Some y | _ -> None) !surgery in
              surgery :=
                at c (fun () -> surgery_decl ~syms c.txt (List.map (fun (d : P.line) -> d.txt) body))
                :: !surgery;
              sep keep more
          | c :: cs -> sep (c :: keep) cs
        in
        sep [] rows
  in
  let templates, rows =
    List.partition
      (fun c ->
        List.length (split " = canonical_product base=" c.P.txt) = 2
        || List.length (split " = canonical_batch base=" c.P.txt) = 2)
      rows
  in
  let codes = P.parse_codes_block rows in
  if codes = [] then bad "empty codes declaration";
  if List.exists (fun c -> c.Code.name = Qec_families.operand_base) codes then
    bad "reserved operand-code descriptor name";
  (codes, List.rev !surgery, templates)

(** Exactly one declarations-only codes section; no program, settings, or canonical merge templates are
    inferred or discarded. *)
let parse_catalog text =
  match P.layout text with
  | (header : P.line) :: rows
    when header.ind = 0 && header.txt = "codes:" && List.for_all (fun (row : P.line) -> row.ind > 0) rows ->
      at header (fun () ->
          let codes, surgery, templates = code_declarations rows in
          if templates <> [] then bad "declarations-only catalog cannot contain canonical merge templates";
          (codes, surgery))
  | _ -> bad "declarations-only catalog requires exactly one codes section"

let parse text =
  let params = ref [] and witness = ref [] and codes = ref [] and gadgets = ref [] in
  let merged = ref [] in
  let surgery = ref [] in
  let program = ref None and seen = Hashtbl.create 8 in
  let once key =
    if Hashtbl.mem seen key then bad ("duplicate " ^ key);
    Hashtbl.add seen key ()
  in
  declared_codes := [];
  let rec top = function
    | [] -> ()
    | (l : P.line) :: rest ->
        let remaining =
          at l (fun () ->
              if l.ind <> 0 then bad "unexpected top-level indentation";
              if prefix "params " l.txt then begin
                once "params";
                params := List.map (fun s -> identifier (trim s)) (String.split_on_char ',' (drop 7 l.txt));
                rest
              end
              else if prefix "witness " l.txt then begin
                once "witness";
                witness :=
                  List.map
                    (fun s ->
                      let k, v = pair "=" s in
                      match int_of_string_opt v with
                      | Some n when n >= 0 -> (identifier k, n)
                      | _ -> bad "witness must contain natural-number literals")
                    (String.split_on_char ',' (drop 8 l.txt));
                rest
              end
              else if l.txt = "codes:" then begin
                once "codes";
                let rec take acc = function
                  | c :: cs when c.P.ind > 0 -> take (c :: acc) cs
                  | cs -> (List.rev acc, cs)
                in
                let rows, rest = take [] rest in
                let parsed_codes, parsed_surgery, templates = code_declarations rows in
                codes := parsed_codes;
                surgery := List.rev parsed_surgery;
                declared_codes := !codes;
                merged :=
                  List.map
                    (fun (row : P.line) ->
                      at row (fun () ->
                          (* A joint-measurement template (SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B). *)
                          if List.length (split " = canonical_batch base=" row.txt) = 2 then begin
                            let name, rest = pair " = canonical_batch base=" row.txt in
                            let base, rest = pair " products=" rest in
                            let count, suffix = pair " requires=" rest in
                            let expected =
                              "commuting_products(P) blocks=union(family,block) ancillas=products "
                              ^ "checks=(base_checks,P_i*X[a_i],X[a_i]) check_signs=decoded_outcomes "
                              ^ "check_prepare=|+> check_read=X split=Z"
                            in
                            if suffix <> expected then bad "unsupported canonical batch specification";
                            let name = identifier name and base = identifier base in
                            once ("code " ^ name);
                            if
                              base <> Qec_families.operand_base
                              && not (List.exists (fun c -> c.Code.name = base) !codes)
                            then bad "canonical batch base code is undeclared";
                            match int_of_string_opt count with
                            | Some n when n > 0 -> (name, base, n)
                            | _ -> bad "product count must be positive"
                          end
                          else
                            let name, rest = pair " = canonical_product base=" row.txt in
                            let base, rest = pair " factors=" rest in
                            let count, suffix = pair " requires=" rest in
                            let expected =
                              "commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 "
                              ^ "k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 "
                              ^ "checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes "
                              ^ "check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z"
                            in
                            if suffix <> expected then bad "unsupported canonical product specification";
                            let name = identifier name and base = identifier base in
                            once ("code " ^ name);
                            if
                              base <> Qec_families.operand_base
                              && not (List.exists (fun c -> c.Code.name = base) !codes)
                            then bad "canonical product base code is undeclared";
                            if List.exists (fun c -> c.Code.name = name) !codes then
                              bad "canonical product shadows a base code";
                            match int_of_string_opt count with
                            | Some n when n > 0 -> (name, base, n)
                            | _ -> bad "factor count must be positive"))
                    templates;
                if !codes = [] then bad "empty codes declaration";
                rest
              end
              else if prefix "program[" l.txt || prefix "gadget " l.txt then begin
                let is_program = prefix "program[" l.txt in
                let name, sigtext =
                  if is_program then (
                    once "program";
                    ("program", drop 7 l.txt))
                  else
                    let s = drop 7 l.txt in
                    match String.index_opt s '[' with
                    | Some i -> (identifier (trim (String.sub s 0 i)), drop i s)
                    | None -> bad "gadget requires declared bounds"
                in
                (* `gadget NAME[..](..) magic_in |K> -> LogicalAncilla[lo,hi) ...:` (Qec_ast.gadget.gmagic_in) *)
                let sigtext, gmagic_in =
                  if is_program then (sigtext, [])
                  else
                    (* a plain split: the half-open band `[lo,hi)` does not balance as brackets *)
                    let rec plain s =
                      let w = " magic_in " in
                      let k = String.length w and n = String.length s in
                      let rec find i =
                        if i + k > n then None else if String.sub s i k = w then Some i else find (i + 1)
                      in
                      match find 0 with
                      | None -> [ trim s ]
                      | Some i -> trim (String.sub s 0 i) :: plain (String.sub s (i + k) (n - i - k))
                    in
                    match plain sigtext with
                    | [ s ] -> (s, [])
                    | s :: clauses ->
                        let n = List.length clauses in
                        let clause i c =
                          let c = trim c in
                          let c =
                            if i = n - 1 then
                              if P.ends_with ":" c then String.sub c 0 (String.length c - 1)
                              else bad "declaration must end with `:`"
                            else c
                          in
                          let kind, dst = pair " -> " c in
                          let kind =
                            match trim kind with
                            | "|T>" -> MTState
                            | "|CCZ>" -> MCczState
                            | "|AutoCCZ>" -> MAutoCczState
                            | _ -> bad "unknown magic state species in `magic_in`"
                          in
                          (kind, band "LogicalAncilla" (trim dst))
                        in
                        (s ^ ":", List.mapi clause clauses)
                    | [] -> (sigtext, [])
                in
                let totals, formals = signature sigtext in
                let templates = List.map (fun (n, b, k) -> (n, (b, k))) !merged in
                (* A gadget's carried precondition (`requires …`, Requires): its first body line. *)
                let requires, rest =
                  match rest with
                  | c :: more when c.P.ind > 0 && (not is_program) && prefix "requires " c.txt ->
                      (Requires.parse (drop 9 c.txt), more)
                  | _ -> (Requires.empty, rest)
                in
                let body, rest =
                  match rest with
                  | c :: _ when c.P.ind > 0 -> block formals templates c.ind rest
                  | _ -> bad "declaration has no body (write skip explicitly for an empty program)"
                in
                if is_program then program := Some (totals, formals, body)
                else
                  gadgets :=
                    {
                      gname = name;
                      gformals = formals;
                      gbody = body;
                      gtotals = totals;
                      grequires = requires;
                      gmagic_in;
                    }
                    :: !gadgets;
                rest
              end
              else bad ("unsupported top-level QEC declaration `" ^ l.txt ^ "`"))
        in
        top remaining
  in
  top (P.layout text);
  let totals, formals, body = match !program with Some p -> p | None -> bad "missing program" in
  if !codes = [] then bad "missing code specification";
  let gs = List.rev !gadgets in
  let inferred = Qec_totals.totals_env gs body in
  {
    params = !params;
    witness = !witness;
    codes = !codes;
    fsurgery = List.rev !surgery;
    merged_decls = !merged;
    gadgets = gs;
    prog_formals = formals;
    prog_q = Some totals.t_qubits;
    prog_c = Some totals.t_bits;
    prog_anc = Some totals.t_anc;
    body;
    ftotals = { totals with t_bits = Qec_totals.max_idx totals.t_bits inferred.t_bits };
  }
