(* lp_surgery: a thickened hypergraph-surgery window on one block of a canonical lifted-product code (Lp_surgery;
   arXiv:2607.28605v2), its admission certificate and its fault-distance obligations; and the code's canonical
   extractor (Lp_extractor).

   usage: lp_surgery window SEED --name CODE --d D [--pivots a,b,..] --layers M --copies T
                     (--products "Z0 Z1 & X2 & .." | --preset all-z|all-x|pairs-z|pairs-xz|column-z [--column J] [--count N])
                     [--rounds R] [-o OUT.qec]
            builds the window, checks it with the admission certificate (Qec_surgery_certificate) and prints
            the obligations (Lp_surgery.certify) as JSON; with -o writes a `.qec` program whose one gadget
            opens the window on one block, extracts R rounds (default D), decodes and splits
          lp_surgery star SEED --name CODE --d D [--pivots a,b,..] --layers M --copies T --products "Z3*Z0 & X7*Z0 & .." [-o OUT.qec]
            a window over several blocks: each product is a factor on block 0 times a factor on its own further
            block; the same checks, with the system certificate, and the obligations of the whole window
          lp_surgery extractor SEED --name CODE --d D [--pivots a,b,..] [--letter X|Z]
            the canonical extractor of a block (Lp_extractor), for the products of each letter: its figures and
            its certificate, as JSON
          lp_surgery certify SEED --name CODE --d D [--pivots a,b,..] FILE.qec (--part NAME | --systems [--certificate-only])
            the same checks on a part read from FILE, or on every system FILE declares (each with the system
            certificate and the obligations of its whole window) and on FILE's surgery statements (the
            certificate's statement checks); --certificate-only leaves the obligations out (they need the
            symplectic rank of the whole merged code); the code is rebuilt from the seed, not read

   A product is written as letters with canonical labels; `&` separates products. Exit 1 when the certificate
   refuses or an obligation fails. *)
open Formalrv_compile

let () = Refusal.report_uncaught "lp_surgery"

let () =
  let args = Array.to_list Sys.argv in
  let get k =
    let rec go = function a :: v :: _ when a = k -> Some v | _ :: r -> go r | [] -> None in
    go args
  in
  let int k d = match get k with Some v -> int_of_string v | None -> d in
  let ints v = List.map int_of_string (List.filter (( <> ) "") (String.split_on_char ',' v)) in
  let usage () =
    prerr_endline
      "usage: lp_surgery window|star|extractor|certify SEED --name CODE --d D [--pivots a,b,..] ... (see the \
       header of bin/lp_surgery.ml)";
    exit 2
  in
  let json_report ~name ~(code : Code.block) ~admitted (r : Lp_surgery.report) extra =
    let esc = String.escaped in
    Printf.printf "{\n  \"part\": \"%s\", \"code\": \"%s\", \"n\": %d, \"k\": %d,\n" name code.Code.name
      code.Code.n code.Code.k;
    Printf.printf "  \"admission_certificate\": \"%s\",\n" (esc admitted);
    Printf.printf
      "  \"layers\": %d, \"copies\": %d, \"vertex_checks\": %d, \"ancilla_qubits\": %d, \"flux_checks\": %d,\n"
      r.Lp_surgery.r_layers r.Lp_surgery.r_copies r.Lp_surgery.vertex_checks r.Lp_surgery.ancilla_qubits
      r.Lp_surgery.flux_checks;
    Printf.printf
      "  \"merged_check_weight\": %d, \"merged_qubit_degree\": %d, \"code_check_weight\": %d, \
       \"code_qubit_degree\": %d,\n"
      r.Lp_surgery.check_weight r.Lp_surgery.qubit_degree r.Lp_surgery.base_check_weight
      r.Lp_surgery.base_qubit_degree;
    Printf.printf "  \"merged_logical_qubits\": %d,%s\n" r.Lp_surgery.merged_logicals extra;
    Printf.printf "  \"obligations\": [\n%s\n  ]\n}\n"
      (String.concat ",\n"
         (List.map
            (fun (o : Lp_surgery.obligation) ->
              Printf.sprintf "    {\"holds\": %b, \"obligation\": \"%s\", \"detail\": \"%s\"}"
                o.Lp_surgery.holds (esc o.Lp_surgery.oname) (esc o.Lp_surgery.detail))
            r.Lp_surgery.obligations))
  in
  match args with
  | _ :: cmd :: seed :: _ -> (
      try
        let s = Lp_canonical.find_named seed in
        let pivots = Option.map ints (get "--pivots") in
        let can = match Lp_canonical.canonical ?pivots s with Ok c -> c | Error m -> failwith m in
        let name = match get "--name" with Some n -> n | None -> failwith "--name CODE is required" in
        let d = match get "--d" with Some d -> int_of_string d | None -> failwith "--d D is required" in
        let code = Lp_canonical.block ~name ~d can in
        let sym = Lp_canonical.symmetry ~name:"sigma" ~code:name can in
        let admit pt =
          try
            ignore (Surgery_parts.check_part ~syms:[ sym ] [ code ] pt);
            "admitted"
          with Surgery_parts.Invalid m -> "refused: " ^ m
        in
        match cmd with
        | "extractor" ->
            (* the canonical extractor of a block, for the products of one letter: its figures and its certificate *)
            let ok = ref true in
            let one letter =
              let x =
                Lp_extractor.build ~lift:s.Lp_canonical.l ~labels:(Lp_canonical.canonical_count can) code
                  letter
              in
              let f = Lp_extractor.figures x in
              let certificate =
                match Lp_extractor.certify x with
                | Ok () -> "certified"
                | Error m ->
                    ok := false;
                    "refused: " ^ m
              in
              Printf.sprintf
                "    {\"letter\": \"%s\", \"certificate\": \"%s\", \"lines\": %d, \"vertex_checks\": %d, \
                 \"edge_qubits\": %d, \"flux_checks\": %d, \"flux_orbits\": %d, \"guards\": %d, \
                 \"labels_of_a_guard\": %d, \"graph_degree\": %d, \"vertex_check_weight\": %d, \
                 \"check_weight\": %d, \"edges_a_check_may_take\": %d, \"edges_of_the_lighter_matching\": \
                 %d, \"flux_weight\": %d}"
                (Qppm_ast.pkind_pretty letter) (String.escaped certificate)
                (Array.length x.Lp_extractor.lines) f.Lp_extractor.fvertices f.Lp_extractor.fedges
                f.Lp_extractor.fflux f.Lp_extractor.forbits f.Lp_extractor.fguards
                f.Lp_extractor.fguard_labels f.Lp_extractor.fdegree f.Lp_extractor.fvertex_weight
                f.Lp_extractor.fcheck_weight f.Lp_extractor.fcheck_added f.Lp_extractor.fcheck_paper
                f.Lp_extractor.fflux_weight
            in
            let letters =
              match get "--letter" with
              | Some "X" -> [ Qppm_ast.X ]
              | Some "Z" -> [ Qppm_ast.Z ]
              | Some l -> failwith ("--letter " ^ l)
              | None -> [ Qppm_ast.X; Qppm_ast.Z ]
            in
            Printf.printf
              "{\n\
              \  \"code\": \"%s\", \"n\": %d, \"k\": %d, \"lift\": %d, \"canonical_labels\": %d,\n\
              \  \"extractors\": [\n\
               %s\n\
              \  ]\n\
               }\n"
              code.Code.name code.Code.n code.Code.k s.Lp_canonical.l (Lp_canonical.canonical_count can)
              (String.concat ",\n" (List.map one letters));
            if not !ok then exit 1
        | "window" ->
            let kc = Lp_canonical.canonical_count can in
            let count = int "--count" kc in
            let products =
              match (get "--products", get "--preset") with
              | Some text, _ ->
                  List.map
                    (fun p ->
                      List.map
                        (fun w ->
                          let l =
                            match w.[0] with
                            | 'X' -> Qppm_ast.X
                            | 'Z' -> Qppm_ast.Z
                            | 'Y' -> Qppm_ast.Y
                            | _ -> failwith ("factor " ^ w)
                          in
                          (l, int_of_string (String.sub w 1 (String.length w - 1))))
                        (List.filter (( <> ) "") (String.split_on_char ' ' p)))
                    (String.split_on_char '&' text)
              | None, Some "all-z" -> List.init count (fun i -> [ (Qppm_ast.Z, i) ])
              | None, Some "all-x" -> List.init count (fun i -> [ (Qppm_ast.X, i) ])
              | None, Some "pairs-z" ->
                  List.init (count / 2) (fun i -> [ (Qppm_ast.Z, 2 * i); (Qppm_ast.Z, (2 * i) + 1) ])
              | None, Some "pairs-xz" ->
                  List.init (count / 2) (fun i -> [ (Qppm_ast.X, 2 * i); (Qppm_ast.Z, (2 * i) + 1) ])
              | None, Some "column-z" ->
                  (* single-body Z on the canonical labels of grid column --column (all rows, all positions) *)
                  let r = Lp_canonical.grid can and col = int "--column" 0 in
                  List.filteri
                    (fun i _ -> i < count)
                    (List.filter_map
                       (fun lab -> if lab mod (r * r) mod r = col then Some [ (Qppm_ast.Z, lab) ] else None)
                       (List.init kc Fun.id))
              | _ -> failwith "--products or --preset all-z|all-x|pairs-z|pairs-xz is required"
            in
            let wname = Option.value ~default:"LPW" (get "--part") in
            let b =
              Lp_merged_codes.build ~kc ~name:wname ~layers:(int "--layers" 1) ~copies:(int "--copies" 1) code
                products
            in
            let admitted = admit b.Lp_merged_codes.part in
            let r = Lp_surgery.certify ~d can code b.Lp_merged_codes.part in
            let stabs = List.length code.Code.stabs in
            let rows = stabs + r.Lp_surgery.vertex_checks + r.Lp_surgery.flux_checks in
            json_report ~name:wname ~code ~admitted r
              (Printf.sprintf
                 "\n\
                 \  \"products\": %d, \"also_measured\": %d, \"skeleton\": {\"vertices\": %d, \
                  \"core_edges\": %d, \"augmentation_edges\": %d}, \"rows_per_round\": %d,"
                 (List.length products)
                 (List.length b.Lp_merged_codes.extra)
                 b.Lp_merged_codes.vertices b.Lp_merged_codes.core b.Lp_merged_codes.aug rows);
            (match get "-o" with
            | None -> ()
            | Some out ->
                let a = b.Lp_merged_codes.part.Qec_ast.pancilla in
                let t = b.Lp_merged_codes.system.Qec_ast.smeasures in
                let rounds = int "--rounds" d in
                let target ops =
                  String.concat " "
                    (List.map
                       (fun (l, i) -> Printf.sprintf "%s[LogicData[0][%d]]" (Qppm_ast.pkind_pretty l) i)
                       ops)
                in
                let prods = String.concat " & " (List.map target (products @ b.Lp_merged_codes.extra)) in
                let frame = Printf.sprintf "[LogicData: 1, c: %d, ancilla: %d]" (t + a) (a + rows) in
                let buf = Buffer.create (1 lsl 20) in
                let add l =
                  Buffer.add_string buf l;
                  Buffer.add_char buf '\n'
                in
                add "codes:";
                List.iter add (Qec_print.code_lines code);
                List.iter add (Qec_print.surgery_decl_lines (Qec_ast.SSym sym));
                List.iter add (Qec_print.surgery_decl_lines (Qec_ast.SPart b.Lp_merged_codes.part));
                List.iter add (Qec_print.surgery_decl_lines (Qec_ast.SSystem b.Lp_merged_codes.system));
                add "";
                add
                  (Printf.sprintf
                     "gadget surgeryWindow%s(rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, \
                      rv_recbase, %s[1] LogicData):"
                     frame name);
                add (Printf.sprintf "  alloc ancilla[0,%d)" a);
                add
                  (Printf.sprintf
                     "  %s W = surgery %s on LogicData[0] with ancilla[0,%d) -> c[0,%d) commuting=proved \
                      distinct=proved"
                     b.Lp_merged_codes.system.Qec_ast.sname prods a t);
                add
                  (Printf.sprintf "  extract surgery W rounds=%d using ancilla[%d,%d) -> syndrome[0,%d)"
                     rounds a (a + rows) (rounds * rows));
                add (Printf.sprintf "  decode rounds=%d syndrome[0,%d)" rounds (rounds * rows));
                add (Printf.sprintf "  decode rounds=%d c[0,%d)" rounds t);
                add (Printf.sprintf "  %s = split W -> c[%d,%d)" prods t (t + a));
                add "";
                add (Printf.sprintf "program%s (%s[1] LogicData):" frame name);
                add "  surgeryWindow(0, 0, 0, 0, 0, LogicData)";
                let oc = open_out_bin out in
                Buffer.output_buffer oc buf;
                close_out oc);
            if admitted <> "admitted" || not (Lp_surgery.all_hold r) then exit 1
        | "star" ->
            (* products `Z3*Z0 & X7*Z0 ..`: a factor on the data block times a factor on the product's own port block *)
            let kc = Lp_canonical.canonical_count can in
            let fac w =
              let l =
                match w.[0] with 'X' -> Qppm_ast.X | 'Z' -> Qppm_ast.Z | _ -> failwith ("factor " ^ w)
              in
              (l, int_of_string (String.sub w 1 (String.length w - 1)))
            in
            let products =
              match get "--products" with
              | Some text ->
                  List.map
                    (fun p ->
                      match String.split_on_char '*' (String.trim p) with
                      | [ a; b ] -> (fac (String.trim a), fac (String.trim b))
                      | _ -> failwith ("product " ^ p))
                    (String.split_on_char '&' text)
              | None -> failwith "--products \"Z3*Z0 & X7*Z0\" is required"
            in
            let wname = Option.value ~default:"LPS" (get "--part") in
            let st =
              Lp_merged_codes.build_star ~kc ~port_kc:kc ~name:wname ~layers:(int "--layers" 1)
                ~copies:(int "--copies" 1) code code products
            in
            let np = List.length products in
            let codes = Array.make (np + 1) code in
            let admitted =
              try
                let views =
                  List.map
                    (fun (p : Qec_ast.surgery_part) ->
                      (p.Qec_ast.pname, Surgery_parts.check_part ~syms:[ sym ] [ code ] p))
                    st.Lp_merged_codes.parts
                in
                ignore (Surgery_system.check_system views st.Lp_merged_codes.ssystem);
                "admitted"
              with Surgery_parts.Invalid m -> "refused: " ^ m
            in
            let jcode, jpart = Lp_surgery.joint codes st in
            let r = Lp_surgery.certify ~blocks:(np + 1) ~d can jcode jpart in
            let stabs = List.length code.Code.stabs in
            let part_of_slot =
              List.concat_map
                (function Qec_ast.SrSlot (lo, hi, pn) -> List.init (hi - lo) (fun _ -> pn) | _ -> [])
                st.Lp_merged_codes.ssystem.Qec_ast.srows
            in
            let find pn =
              List.find (fun (p : Qec_ast.surgery_part) -> p.Qec_ast.pname = pn) st.Lp_merged_codes.parts
            in
            let rows =
              List.fold_left
                (fun acc pn ->
                  acc + stabs
                  + List.length
                      (List.filter
                         (function Qec_ast.PrNew _ | Qec_ast.PrFlux _ -> true | _ -> false)
                         (find pn).Qec_ast.prows))
                0 part_of_slot
              + List.length
                  (List.filter
                     (function Qec_ast.SrFlux _ -> true | _ -> false)
                     st.Lp_merged_codes.ssystem.Qec_ast.srows)
            in
            let a =
              st.Lp_merged_codes.bridges
              + List.fold_left (fun acc pn -> acc + (find pn).Qec_ast.pancilla) 0 part_of_slot
            in
            json_report ~name:wname ~code ~admitted r
              (Printf.sprintf
                 "\n\
                 \  \"products\": %d, \"also_measured\": %d, \"slots\": %d, \"bridge_qubits\": %d, \
                  \"window_ancilla\": %d, \"rows_per_round\": %d,"
                 np
                 (List.length st.Lp_merged_codes.sextra)
                 (np + 1) st.Lp_merged_codes.bridges a rows);
            (match get "-o" with
            | None -> ()
            | Some out ->
                let rounds = int "--rounds" d in
                let target j ((dl, ds), (pl, ps)) =
                  Printf.sprintf "%s[LogicData[0][%d]] %s[LogicData[%d][%d]]" (Qppm_ast.pkind_pretty dl) ds
                    (Qppm_ast.pkind_pretty pl) (j + 1) ps
                in
                (* then the declared rows the slots' own windows measure, each a product on its slot's block *)
                let also (sl, (lt, sx)) =
                  Printf.sprintf "%s[LogicData[%d][%d]]" (Qppm_ast.pkind_pretty lt) sl sx
                in
                let prods =
                  String.concat " & " (List.mapi target products @ List.map also st.Lp_merged_codes.sextra)
                in
                let t = st.Lp_merged_codes.ssystem.Qec_ast.smeasures in
                let frame =
                  Printf.sprintf "[LogicData: %d, c: %d, ancilla: %d]" (np + 1) (t + a) (a + rows)
                in
                let buf = Buffer.create (1 lsl 20) in
                let add l =
                  Buffer.add_string buf l;
                  Buffer.add_char buf '\n'
                in
                add "codes:";
                List.iter add (Qec_print.code_lines code);
                List.iter add (Qec_print.surgery_decl_lines (Qec_ast.SSym sym));
                List.iter
                  (fun p -> List.iter add (Qec_print.surgery_decl_lines (Qec_ast.SPart p)))
                  st.Lp_merged_codes.parts;
                List.iter add (Qec_print.surgery_decl_lines (Qec_ast.SSystem st.Lp_merged_codes.ssystem));
                add "";
                add
                  (Printf.sprintf
                     "gadget surgeryWindow%s(rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, \
                      rv_recbase, %s[%d] LogicData):"
                     frame name (np + 1));
                add (Printf.sprintf "  alloc ancilla[0,%d)" a);
                add
                  (Printf.sprintf
                     "  %s W = surgery %s on %s with ancilla[0,%d) -> c[0,%d) commuting=proved \
                      distinct=proved"
                     st.Lp_merged_codes.ssystem.Qec_ast.sname prods
                     (String.concat ", " (List.init (np + 1) (fun i -> Printf.sprintf "LogicData[%d]" i)))
                     a t);
                add
                  (Printf.sprintf "  extract surgery W rounds=%d using ancilla[%d,%d) -> syndrome[0,%d)"
                     rounds a (a + rows) (rounds * rows));
                add (Printf.sprintf "  decode rounds=%d syndrome[0,%d)" rounds (rounds * rows));
                add (Printf.sprintf "  decode rounds=%d c[0,%d)" rounds t);
                add (Printf.sprintf "  %s = split W -> c[%d,%d)" prods t (t + a));
                add "";
                add (Printf.sprintf "program%s (%s[%d] LogicData):" frame name (np + 1));
                add "  surgeryWindow(0, 0, 0, 0, 0, LogicData)";
                let oc = open_out_bin out in
                Buffer.output_buffer oc buf;
                close_out oc);
            if admitted <> "admitted" || not (Lp_surgery.all_hold r) then exit 1
        | "certify" ->
            let path =
              match List.filter (fun a -> Filename.check_suffix a ".qec") args with
              | p :: _ -> p
              | [] -> failwith "FILE.qec is required"
            in
            let text = Artifact_io.read_file path in
            let decls =
              try (Qec_text_input.parse text).Qec_ast.fsurgery
              with _ -> snd (Qec_text_input.parse_catalog text)
            in
            if List.mem "--systems" args then begin
              (* every system of the file: its parts and the system by the admission certificate, then the
                   obligations of the whole window (the slots' blocks side by side, the bridges as ancilla) *)
              let parts = List.filter_map (function Qec_ast.SPart p -> Some p | _ -> None) decls in
              let systems = List.filter_map (function Qec_ast.SSystem y -> Some y | _ -> None) decls in
              if systems = [] then failwith ("no system in " ^ path);
              List.iter
                (fun (p : Qec_ast.surgery_part) ->
                  if p.Qec_ast.pcode <> name then
                    failwith
                      (Printf.sprintf "part %s is on code %s, not %s" p.Qec_ast.pname p.Qec_ast.pcode name))
                parts;
              let views =
                lazy
                  (List.map
                     (fun (p : Qec_ast.surgery_part) ->
                       (p.Qec_ast.pname, Surgery_parts.check_part ~syms:[ sym ] [ code ] p))
                     parts)
              in
              let ok = ref true in
              (* the file's surgery statements against their systems (A-T1 to A-T6), when the file is a program *)
              let statements =
                match Qec_text_input.parse text with
                | f -> (
                    match Qec_surgery_certificate.validate f with
                    | Ok () -> "admitted"
                    | Error m ->
                        ok := false;
                        "refused: " ^ m)
                | exception _ -> "not checked: the file declares no program"
              in
              Printf.printf "{\n\"statements_certificate\": \"%s\",\n\"systems\": [\n"
                (String.escaped statements);
              List.iteri
                (fun i (y : Qec_ast.surgery_system) ->
                  let slots =
                    List.fold_left
                      (fun acc -> function Qec_ast.SrSlot (_, hi, _) -> max acc hi | _ -> acc)
                      0 y.Qec_ast.srows
                  in
                  let admitted =
                    try
                      ignore (Surgery_system.check_system (Lazy.force views) y);
                      "admitted"
                    with Surgery_parts.Invalid m -> "refused: " ^ m
                  in
                  if i > 0 then print_string ",\n";
                  if List.mem "--certificate-only" args then begin
                    Printf.printf
                      "{\"part\": \"%s\", \"admission_certificate\": \"%s\", \"products\": %d, \"slots\": \
                       %d, \"bridge_qubits\": %d}\n"
                      y.Qec_ast.sname (String.escaped admitted) y.Qec_ast.smeasures slots y.Qec_ast.sbridges;
                    if admitted <> "admitted" then ok := false
                  end
                  else begin
                    let jcode, jpart =
                      Lp_surgery.joint (Array.make slots code)
                        { Lp_merged_codes.parts; ssystem = y; bridges = y.Qec_ast.sbridges; sextra = [] }
                    in
                    let r = Lp_surgery.certify ~blocks:slots ~d can jcode jpart in
                    json_report ~name:y.Qec_ast.sname ~code ~admitted r
                      (Printf.sprintf "\n  \"products\": %d, \"slots\": %d, \"bridge_qubits\": %d,"
                         y.Qec_ast.smeasures slots y.Qec_ast.sbridges);
                    if admitted <> "admitted" || not (Lp_surgery.all_hold r) then ok := false
                  end)
                systems;
              print_string "]\n}\n";
              if not !ok then exit 1
            end
            else begin
              let pname =
                match get "--part" with
                | Some p -> p
                | None -> failwith "--part NAME or --systems is required"
              in
              let pt =
                match
                  List.find_map
                    (function Qec_ast.SPart p when p.Qec_ast.pname = pname -> Some p | _ -> None)
                    decls
                with
                | Some p -> p
                | None -> failwith ("no part " ^ pname ^ " in " ^ path)
              in
              let admitted = admit pt in
              let r = Lp_surgery.certify ~d can code pt in
              json_report ~name:pname ~code ~admitted r "";
              if admitted <> "admitted" || not (Lp_surgery.all_hold r) then exit 1
            end
        | _ -> usage ()
      with Lp_canonical.Refused m | Lp_merged_codes.Refused m | Failure m ->
        prerr_endline ("lp_surgery: " ^ m);
        exit 1)
  | _ -> usage ()
