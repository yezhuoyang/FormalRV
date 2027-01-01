open Formalrv_compile

let require label condition = if not condition then failwith label
let empty = { Qppm_ast.empty_file with prog_body = Some Qppm_ast.Nop }
let target = (Rules1.compile (Code.of_name "surface" 1) empty).Rules1.file

let refused label code source =
  require (label ^ ": code gate accepted") (not (Code.check_wf code).Code.wf_ok);
  (match Rules1.compile code source with
  | _ -> failwith (label ^ ": lowered")
  | exception Lowering_context.Refuse1 _ -> ());
  match Sysc_admit.admit { target with codes = [ code ] } with
  | _ -> failwith (label ^ ": admitted")
  | exception Sysc_ir.Refused _ -> ()

(* The product of two rows without their signs, and the power of i it carries with them. *)
let row_product (a : Code.oper) (b : Code.oper) =
  let phase = ref (2 * (Bool.to_int a.negative + Bool.to_int b.negative)) in
  let times p q =
    match (p, q) with
    | Code.PX, Code.PY -> (Some Code.PZ, 1)
    | Code.PY, Code.PZ -> (Some Code.PX, 1)
    | Code.PZ, Code.PX -> (Some Code.PY, 1)
    | Code.PY, Code.PX -> (Some Code.PZ, 3)
    | Code.PZ, Code.PY -> (Some Code.PX, 3)
    | Code.PX, Code.PZ -> (Some Code.PY, 3)
    | _ -> (None, 0)
  in
  let both =
    List.filter_map
      (fun (q, p) ->
        match Code.letter_at b q with
        | None -> Some (q, p)
        | Some p' ->
            let letter, i = times p p' in
            phase := !phase + i;
            Option.map (fun l -> (q, l)) letter)
      a.sites
  in
  ( { Code.negative = false; sites = both @ List.filter (fun (q, _) -> Code.letter_at a q = None) b.sites },
    !phase land 3 )

(* Independent finite group enumeration uses the existing site-by-site Pauli
   product, not the new bitset elimination. It checks rank and signed dependencies. *)
let reference rows =
  let products =
    List.fold_left
      (fun products row ->
        products
        @ List.map
            (fun (old, phase) ->
              let next, extra = row_product old row in
              (next, (phase + extra) land 3))
            products)
      [ ({ Code.negative = false; sites = [] }, 0) ]
      rows
  in
  let unsigned =
    products |> List.map (fun (row, _) -> List.sort compare row.Code.sites) |> List.sort_uniq compare
  in
  let rec log n = if n = 1 then 0 else 1 + log (n / 2) in
  (log (List.length unsigned), List.for_all (fun (row, phase) -> row.Code.sites <> [] || phase = 0) products)

let () =
  List.iter
    (fun path ->
      let source = Artifact_io.read_file path |> Qppm_parse.parse_file in
      let name, d = Option.get source.Qppm_ast.code_decl in
      let code = Code.resolve ~declared:source.codes_decl name d in
      refused path code source)
    [
      "../fixtures/translation/AnticommutingLogicalX.qppm";
      "../fixtures/translation/InconsistentSignedCode.qppm";
    ];
  let trivial : Code.block =
    {
      name = "Two";
      n = 2;
      k = 2;
      d = 1;
      stabs = [];
      log_x = [ Code.oper_of_word "XI"; Code.oper_of_word "IX" ];
      log_z = [ Code.oper_of_word "ZI"; Code.oper_of_word "IZ" ];
      phases = [];
      tgates = [];
    }
  in
  refused "same-axis Z" { trivial with log_z = [ Code.oper_of_word "ZI"; Code.oper_of_word "XZ" ] } empty;
  let signed : Code.block =
    {
      name = "Signed";
      n = 3;
      k = 1;
      d = 1;
      stabs = [ Code.oper_of_word "XXI"; Code.oper_of_word ~negative:true "YYI"; Code.oper_of_word "ZZI" ];
      log_x = [ Code.oper_of_word "IIX" ];
      log_z = [ Code.oper_of_word "IIZ" ];
      phases = [];
      tgates = [];
    }
  in
  require "consistent signed redundant checks accepted" (Code.check_wf signed).wf_ok;
  ignore (Rules1.compile signed empty);
  let row = List.hd signed.stabs in
  require "same-sign redundant check accepted"
    (Code.check_wf { signed with stabs = row :: signed.stabs }).wf_ok;
  refused "opposite-sign duplicate"
    { signed with stabs = { row with negative = not row.negative } :: signed.stabs }
    empty;
  let letters = [ "I"; "X"; "Y"; "Z" ] in
  let words =
    List.concat_map
      (fun a ->
        List.filter_map (fun b -> if a = b && a = "I" then None else Some (Code.oper_of_word (a ^ b))) letters)
      letters
  in
  let checked = ref 0 in
  List.iter
    (fun a ->
      List.iter
        (fun b ->
          List.iter
            (fun c ->
              if Code.commutes a b && Code.commutes a c && Code.commutes b c then
                for signs = 0 to 7 do
                  let rows =
                    List.mapi
                      (fun i row -> { row with Code.negative = signs land (1 lsl i) <> 0 })
                      [ a; b; c ]
                  in
                  let expected = reference rows in
                  require "small signed elimination differs from finite group"
                    (Code.symplectic_analysis 2 rows = expected);
                  let wide =
                    List.map
                      (fun row ->
                        {
                          row with
                          Code.sites = List.map (fun (q, p) -> (Sys.int_size - 1 + q, p)) row.Code.sites;
                        })
                      rows
                  in
                  require "signed elimination fails across machine-word boundary"
                    (Code.symplectic_analysis (Sys.int_size + 1) wide = expected);
                  incr checked
                done)
            words)
        words)
    words;
  let random = Random.State.make [| 2026; 916; 317 |] in
  let product rows =
    let row, phase =
      List.fold_left
        (fun (old, phase) row ->
          let next, extra = row_product old row in
          (next, (phase + extra) land 3))
        ({ Code.negative = false; sites = [] }, 0)
        rows
    in
    require "commuting product has a real phase" (phase = 0 || phase = 2);
    { row with negative = phase = 2 }
  in
  for sample = 0 to 127 do
    let rank = 3 + (sample mod 2) in
    let rec basis attempts rows =
      if List.length rows = rank then rows
      else begin
        require "basis search exhausted" (attempts > 0);
        let word = String.init 4 (fun _ -> "IXYZ".[Random.State.int random 4]) in
        let row = Code.oper_of_word ~negative:(Random.State.bool random) word in
        if List.for_all (Code.commutes row) rows && fst (reference (row :: rows)) = List.length rows + 1 then
          basis (attempts - 1) (row :: rows)
        else basis (attempts - 1) rows
      end
    in
    let rows = basis 10000 [] in
    let redundant = product rows in
    let good = rows @ [ product (List.tl rows); redundant ] in
    let bad = rows @ [ product (List.tl rows); { redundant with negative = not redundant.negative } ] in
    require "larger consistent group reference" (reference good = (rank, true));
    require "larger inconsistent group reference" (reference bad = (rank, false));
    List.iter
      (fun group ->
        require "larger signed elimination differs from group enumeration"
          (Code.symplectic_analysis 4 group = reference group))
      [ good; bad ]
  done;
  Printf.printf
    "code basis gate: both lowerings reject malformed codes; %d signed groups checked twice, plus 256 \
     rank-three/four dependency cases\n"
    !checked
