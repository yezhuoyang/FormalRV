(* The window generator (Surgery_generator) is checked by the certificate it does not trust: for every product
   set below, its part and system are printed, read back, and accepted by Qec_surgery_certificate.
   With `--qec FILE` (opt-in, not part of the default run) it also generates and certifies windows on the code
   declared by FILE, read through Artifact_io, and prints their sizes and the generator's and the certificate's
   CPU time and peak heap: the LP24 measurement of the parallel-surgery plan. *)
open Formalrv_compile

let code_text = String.concat "\n" [
  "codes:";
  "  FourTwoTwo [[4,2,2]]:";
  "    stab    X[0]X[1]X[2]X[3]";
  "    stab    Z[0]Z[1]Z[2]Z[3]";
  "    logX[0] X[0]X[1]";
  "    logX[1] X[0]X[2]";
  "    logZ[0] Z[0]Z[2]";
  "    logZ[1] Z[0]Z[1]";
  "  Steane [[7,1,3]]:";
  "    stab    X[3]X[4]X[5]X[6]";
  "    stab    X[1]X[2]X[5]X[6]";
  "    stab    X[0]X[2]X[4]X[6]";
  "    stab    Z[3]Z[4]Z[5]Z[6]";
  "    stab    Z[1]Z[2]Z[5]Z[6]";
  "    stab    Z[0]Z[2]Z[4]Z[6]";
  "    logX[0] X[0]X[1]X[2]";
  "    logZ[0] Z[0]Z[1]Z[2]" ]

(* the merged rows of one round of a part: the code's base checks (kept or deformed) and its new checks *)
let checks_of = Hashtbl.create 4
let rows_of_part (p : Qec_ast.surgery_part) =
  Hashtbl.find checks_of p.pcode + List.length (List.filter (function Qec_ast.PrNew _ -> true | _ -> false) p.prows)

(* the declared codes section of a .qec file (read through Artifact_io): "codes:" and its indented rows *)
let codes_section path =
  let lines = String.split_on_char '\n' (Formalrv_compile.Artifact_io.read_file path) in
  let rec from = function [] -> [] | l :: r -> if String.trim l = "codes:" then l :: body r else from r
  and body = function l :: r when String.length l > 0 && (l.[0] = ' ' || l.[0] = '\t') -> l :: body r | _ -> [] in
  String.concat "\n" (List.map (fun l -> let n = String.length l in
      if n > 0 && l.[n - 1] = '\r' then String.sub l 0 (n - 1) else l) (from lines))

(* the admission checks a window file meets besides the certificate (operand families, scalar scope): their
   matches must cover the surgery statements *)
let admit (f : Qec_ast.qec_file) =
  match Qec_operand_families.validate f with
  | Error m -> Error ("operand families: " ^ m)
  | Ok () -> (match Qec_scalar_scope.validate f with
      | Error m -> Error ("scalar scope: " ^ m)
      | Ok () -> Qec_surgery_certificate.validate f)

(* A window as a program: either the statements in the program body, or (~gadget:true) one gadget holding them
   and a program that calls it, so that the staged compiler sees a call (form asked for by its owner). *)
let window_text ~gadget code_text code_name ns decl sys prods a t rows =
  let body = [
    Printf.sprintf "alloc ancilla[0,%d)" a;
    Printf.sprintf "%s W = surgery %s on %s with ancilla[0,%d) -> c[0,%d) commuting=proved distinct=proved" sys prods
      (String.concat ", " (List.init ns (fun s -> Printf.sprintf "LogicData[%d]" s))) a t;
    Printf.sprintf "extract surgery W rounds=2 using ancilla[%d,%d) -> syndrome[0,%d)" a (a + rows) (2 * rows);
    Printf.sprintf "decode rounds=2 syndrome[0,%d)" (2 * rows);
    Printf.sprintf "decode rounds=2 c[0,%d)" t;
    Printf.sprintf "%s = split W -> c[%d,%d)" prods t (t + a) ] in
  let indent l = List.map (fun s -> "  " ^ s) l in
  let frame = Printf.sprintf "[LogicData: %d, c: %d, ancilla: %d]" ns (t + a) (a + rows) in
  String.concat "\n" ([ code_text; decl; "" ]
    @ (if gadget then
         (Printf.sprintf "gadget surgeryWindow%s(rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, %s[%d] LogicData):" frame code_name ns
          :: indent body)
         @ [ ""; Printf.sprintf "program%s (%s[%d] LogicData):" frame code_name ns; "  surgeryWindow(0, 0, 0, 0, 0, LogicData)" ]
       else (Printf.sprintf "program%s (%s[%d] LogicData):" frame code_name ns :: indent body))
    @ [ "" ])

(* [sym]: a code symmetry printed before the part; the part's and system's rows are then printed as families *)
let file_for ?(gadget = false) ?(code_text = code_text) ?sym code_name (w : Surgery_generator.window) (products : (Qppm_ast.pkind * int) list list) =
  let syms = Option.to_list sym in
  let decl = String.concat "\n" (List.concat_map (fun y -> Qec_print.surgery_decl_lines (Qec_ast.SSym y)) syms
                                 @ Qec_print.surgery_decl_lines ~syms (Qec_ast.SPart w.part)
                                 @ Qec_print.surgery_decl_lines ~syms (Qec_ast.SSystem w.system)) in
  let target ops = String.concat " " (List.map (fun (l, i) -> Printf.sprintf "%s[LogicData[0][%d]]" (Qppm_ast.pkind_pretty l) i) ops) in
  window_text ~gadget code_text code_name 1 decl w.system.sname (String.concat " & " (List.map target products))
    w.part.pancilla (List.length products)
    (rows_of_part w.part)

let () =
  let codes = (Qec_text_input.parse (code_text ^ "\n\nprogram[LogicData: 1, c: 0, ancilla: 0] (FourTwoTwo[1] LogicData):\n  skip\n")).Qec_ast.codes in
  let code name = List.find (fun (c : Code.block) -> c.name = name) codes in
  List.iter (fun (c : Code.block) -> Hashtbl.replace checks_of c.name (List.length c.stabs)) codes;
  let cases = [
    "FourTwoTwo", [ [ Qppm_ast.Z, 0 ] ];
    "FourTwoTwo", [ [ Qppm_ast.Z, 0 ]; [ Qppm_ast.Z, 1 ] ];
    "FourTwoTwo", [ [ Qppm_ast.X, 1 ] ];
    "FourTwoTwo", [ [ Qppm_ast.Z, 0; Qppm_ast.Z, 1 ] ];
    "FourTwoTwo", [ [ Qppm_ast.X, 0 ]; [ Qppm_ast.X, 1 ] ];
    "Steane", [ [ Qppm_ast.Z, 0 ] ];
    "Steane", [ [ Qppm_ast.X, 0 ] ] ] in
  List.iteri (fun i (cn, products) ->
      let w = Surgery_generator.generate ~name:(Printf.sprintf "Gen%d" i) (code cn) products in
      let text = file_for cn w products in
      (match admit (Qec_text_input.parse (file_for ~gadget:true cn w products)) with
       | Ok () -> ()
       | Error m -> Printf.printf "FAIL case %d: gadget form refused: %s" i m; exit 1
       | exception Qec_text_input.Error m -> Printf.printf "FAIL case %d: gadget form unreadable: %s" i m; exit 1);
      match Qec_text_input.parse text with
      | exception Qec_text_input.Error m -> Printf.printf "FAIL case %d: unreadable: %s\n%s\n" i m text; exit 1
      | f -> (match Qec_surgery_certificate.validate f with
          | Ok () ->
              let bys = List.filter (function Qec_ast.PrBy _ -> true | _ -> false) w.part.prows in
              Printf.printf "case %d (%s, %d products): ancilla %d, sites %d, cokernel %d, by rows %s: certified" i cn
                (List.length products) w.part.pancilla w.part.psites w.part.pcokernel
                (String.concat " " (List.map (function
                     | Qec_ast.PrBy (ops, _) ->
                         String.concat "" (List.map (fun (l, j) -> Printf.sprintf "%s[%d]" (Qppm_ast.pkind_pretty l) j) ops)
                     | _ -> "") bys));
              (* planted defect: without its last `by` row the window must be refused (the rows are independent) *)
              (match List.rev bys with
               | [] -> print_newline ()
               | last :: _ ->
                   let w' = { w with part = { w.part with prows = List.filter (fun r -> r != last) w.part.prows } } in
                   match Qec_surgery_certificate.validate (Qec_text_input.parse (file_for cn w' products)) with
                   | Ok () -> Printf.printf "\nFAIL case %d: accepted without its last by row\n" i; exit 1
                   | Error _ -> print_endline "; without its last by row: refused")
          | Error m -> Printf.printf "FAIL case %d: refused: %s\n%s\n" i m text; exit 1))
    cases;
  (* bridged systems: products across bound blocks; slot s is bound to LogicData[s] *)
  let sys_file ?(gadget = false) cn ns (w : Surgery_generator.system_window) (products : (int * Qppm_ast.pkind * int) list list) =
    let decl = String.concat "\n" (List.concat_map (fun p -> Qec_print.surgery_decl_lines (Qec_ast.SPart p)) w.parts
                                   @ Qec_print.surgery_decl_lines (Qec_ast.SSystem w.bsystem)) in
    let a = List.fold_left (fun acc (p : Qec_ast.surgery_part) -> acc + p.pancilla) w.bsystem.sbridges w.parts in
    let target ops = String.concat " " (List.map (fun (s, l, i) -> Printf.sprintf "%s[LogicData[%d][%d]]" (Qppm_ast.pkind_pretty l) s i) ops) in
    window_text ~gadget code_text cn ns decl w.bsystem.sname (String.concat " & " (List.map target products)) a (List.length products)
      (List.fold_left (fun acc p -> acc + rows_of_part p) 0 w.parts) in
  let verdict_of text =
    match admit (Qec_text_input.parse text) with
    | exception Qec_text_input.Error m -> `Unreadable m
    | Ok () -> `Ok
    | Error m -> `Refused m in
  (* both forms must agree: statements in the program, and one gadget called by the program *)
  let check_sys label cn ns w products =
    match verdict_of (sys_file cn ns w products), verdict_of (sys_file ~gadget:true cn ns w products) with
    | `Ok, `Ok -> `Ok
    | `Ok, (`Refused m | `Unreadable m) -> `Refused ("gadget form only: " ^ m)
    | (`Refused m | `Unreadable m), _ -> ignore label; `Refused m in
  (* An oracle that does not share the certificate's argument: the whole merged group on every qubit (data of all
     slots, then each part's ancilla, then the bridges), exactness checked on bits, and the frame checked by
     enumerating every operator in the label span (2^(2k x slots) subsets) that commutes with the products. *)
  let oracle cn ns (w : Surgery_generator.system_window) (products : (int * Qppm_ast.pkind * int) list list) =
    let open Surgery_algebra in
    let c = code cn in
    let n = c.n and nslots = ns in
    let parts = Array.of_list w.parts in
    let doff s = s * n in
    let aoff = Array.make (nslots + 1) (nslots * n) in
    Array.iteri (fun s (p : Qec_ast.surgery_part) -> aoff.(s + 1) <- aoff.(s) + p.pancilla) parts;
    let boff = aoff.(nslots) in
    let nq = boff + w.bsystem.sbridges in
    let oper_at off (o : Code.oper) = let p = mk nq in
      List.iter (fun (q, l) -> add_letter p (off + q) l) o.sites; if o.negative then p.e <- (p.e + 2) land 3; p in
    let row_at s (l, i) = oper_at (doff s) (List.nth (match l with Qppm_ast.X -> c.log_x | _ -> c.log_z) i) in
    let base = List.concat (List.init nslots (fun s -> List.map (oper_at (doff s)) c.stabs)) in
    let bridge_of = Hashtbl.create 8 in
    List.iter (function Qec_ast.SrBridge (b, l) -> List.iter (fun si -> Hashtbl.add bridge_of si b) l | _ -> ()) w.bsystem.srows;
    let merged = List.concat (List.init nslots (fun s ->
        let p = parts.(s) in
        let deformed = List.filter_map (function Qec_ast.PrDeform (i, k) -> Some (i, k) | _ -> None) p.prows in
        let kept = List.filteri (fun i _ -> not (List.mem_assoc i deformed)) c.stabs in
        let news = List.filter_map (function Qec_ast.PrNew (neg, site, anc) -> Some (neg, site, anc) | _ -> None) p.prows in
        List.map (oper_at (doff s)) kept
        @ List.map (fun (i, k) -> let r = oper_at (doff s) (List.nth c.stabs i) in add_letter r (aoff.(s) + k) Code.PZ; r) deformed
        @ List.mapi (fun idx (neg, site, anc) ->
            let r = mk nq in
            (match site with Some (l, q) -> add_letter r (doff s + q) (code_pauli l) | None -> ());
            List.iter (fun k -> add_letter r (aoff.(s) + k) Code.PX) anc;
            List.iter (fun b -> add_letter r (boff + b) Code.PX) (Hashtbl.find_all bridge_of (s, idx));
            if neg then r.e <- (r.e + 2) land 3; r) news)) in
    List.iteri (fun i r -> List.iteri (fun j r' -> if i < j && not (commute r r') then failwith "oracle: merged rows anticommute") merged) merged;
    let prods = List.map (fun ops -> let p = mk nq in List.iter (fun (s, l, i) -> mul_into p (row_at s (l, i))) ops; p) products in
    let anc_cols = List.concat_map (fun q -> [ q; nq + q ]) (List.init (nq - nslots * n) (fun i -> nslots * n + i)) in
    let data_only = eliminate_on (List.map (row_bits nq) merged) anc_cols in
    let bb = List.map (row_bits nq) base and pb = List.map (row_bits nq) prods in
    let r1 = rank (data_only @ bb) (2 * nq) and r2 = rank (bb @ pb) (2 * nq) and r12 = rank (data_only @ bb @ pb) (2 * nq) in
    if r1 <> r12 || r2 <> r12 then failwith (Printf.sprintf "oracle: not exact (%d %d %d)" r1 r2 r12);
    (* the frame: f_R over every new check of every slot, for every printed row and every enumerated operator *)
    (* every printed row, R times Z on its bits, commutes with every merged row *)
    let with_z p qs = List.iter (fun q -> add_letter p q Code.PZ) qs; p in
    List.iter (fun r -> if not (List.for_all (commute r) merged) then failwith "oracle: a printed frame row anticommutes with a merged row")
      (List.concat (List.init nslots (fun s ->
           List.filter_map (function
               | Qec_ast.PrBy (ops, bits) -> let p = mk nq in List.iter (fun li -> mul_into p (row_at s li)) ops;
                   Some (with_z p (List.map (fun k -> aoff.(s) + k) bits))
               | _ -> None) parts.(s).prows))
       @ List.filter_map (function
           | Qec_ast.SrBy (ops, bits) -> let p = mk nq in List.iter (fun (s, l, i) -> mul_into p (row_at s (l, i))) ops;
               Some (with_z p (List.map (function Qec_ast.SbAnc (s, k) -> aoff.(s) + k | Qec_ast.SbBridge b -> boff + b) bits))
           | _ -> None) w.bsystem.srows);
    let newchecks = List.concat (List.init nslots (fun s ->
        List.filter_map (function Qec_ast.PrNew (_, Some (l, q), _) -> Some (let t = mk nq in add_letter t (doff s + q) (code_pauli l); t) | _ -> None) parts.(s).prows)) in
    let fvec (r : ps) = let b = Bytes.make ((List.length newchecks + 7) / 8) '\000' in
      List.iteri (fun i t -> if not (commute r t) then flip b i) newchecks; b in
    let printed = List.concat (List.init nslots (fun s ->
        List.filter_map (function Qec_ast.PrBy (ops, _) -> Some (let p = mk nq in List.iter (fun li -> mul_into p (row_at s li)) ops; fvec p) | _ -> None) parts.(s).prows))
      @ List.filter_map (function Qec_ast.SrBy (ops, _) -> Some (let p = mk nq in List.iter (fun (s, l, i) -> mul_into p (row_at s (l, i))) ops; fvec p) | _ -> None) w.bsystem.srows in
    let rp = rank printed (List.length newchecks) in
    let labels = List.concat (List.init nslots (fun s -> List.init c.k (fun i -> (s, Qppm_ast.X, i)) @ List.init c.k (fun i -> (s, Qppm_ast.Z, i)))) in
    let nlab = List.length labels in
    for mask = 1 to (1 lsl nlab) - 1 do
      let p = mk nq in
      List.iteri (fun j (s, l, i) -> if mask land (1 lsl j) <> 0 then mul_into p (row_at s (l, i))) labels;
      if List.for_all (commute p) prods && rank (fvec p :: printed) (List.length newchecks) <> rp then
        failwith (Printf.sprintf "oracle: preserved operator (label mask %d) not covered by the printed frame rows" mask)
    done in
  let bridged = [
    "FourTwoTwo", 2, [ [ 0, Qppm_ast.Z, 0; 1, Qppm_ast.Z, 0 ] ];
    "FourTwoTwo", 2, [ [ 0, Qppm_ast.Z, 0; 1, Qppm_ast.Z, 0 ]; [ 0, Qppm_ast.Z, 1; 1, Qppm_ast.Z, 1 ] ];
    "FourTwoTwo", 2, [ [ 0, Qppm_ast.X, 0; 1, Qppm_ast.Z, 1 ] ];
    "FourTwoTwo", 3, [ [ 0, Qppm_ast.Z, 0; 1, Qppm_ast.Z, 0 ]; [ 1, Qppm_ast.Z, 0; 2, Qppm_ast.Z, 0 ] ];
    "Steane", 2, [ [ 0, Qppm_ast.Z, 0; 1, Qppm_ast.Z, 0 ] ];
    "Steane", 2, [ [ 0, Qppm_ast.X, 0; 1, Qppm_ast.X, 0 ] ];
    "Steane", 3, [ [ 0, Qppm_ast.Z, 0; 1, Qppm_ast.Z, 0; 2, Qppm_ast.Z, 0 ] ] ] in
  List.iteri (fun i (cn, ns, products) ->
      let w = Surgery_generator.generate_system ~name:(Printf.sprintf "Br%d" i) (List.init ns (fun _ -> code cn)) products in
      let sbys = List.filter (function Qec_ast.SrBy _ -> true | _ -> false) w.bsystem.srows in
      (match check_sys "as generated" cn ns w products with
       | `Ok -> Printf.printf "bridged %d (%s x%d, %d products): bridges %d, system by rows %d, ancilla %s: certified" i cn ns
                  (List.length products) w.bsystem.sbridges (List.length sbys)
                  (String.concat "+" (List.map (fun (p : Qec_ast.surgery_part) -> string_of_int p.pancilla) w.parts))
       | `Refused m | `Unreadable m -> Printf.printf "FAIL bridged %d: %s\n%s\n" i m (sys_file cn ns w products); exit 1);
      (match oracle cn ns w products with
       | () -> print_string "; oracle agrees"
       | exception Failure m -> Printf.printf "\nFAIL bridged %d: %s\n" i m; exit 1);
      (* planted defects: each must be refused *)
      let with_rows srows = { w with bsystem = { w.bsystem with srows } } in
      let mutants =
        (match List.rev (List.filter (function Qec_ast.SrBridge _ -> true | _ -> false) w.bsystem.srows) with
         | (Qec_ast.SrBridge (b, l) as last) :: _ ->
             [ "without its last bridge", { (with_rows (List.filter (fun r -> r != last) w.bsystem.srows))
                                            with bsystem = { w.bsystem with sbridges = w.bsystem.sbridges - 1
                                                                          ; srows = List.filter (fun r -> r != last) w.bsystem.srows } };
               (* the removed site lies in the support of some product's half: that product's bridge parity turns odd *)
               "a bridge site removed", with_rows (List.map (fun r -> if r == last then Qec_ast.SrBridge (b, List.tl l) else r)
                                                     w.bsystem.srows) ]
         | _ -> [])
        @ (match List.rev sbys with
           | last :: _ -> [ "without its last system by row", with_rows (List.filter (fun r -> r != last) w.bsystem.srows) ]
           | [] -> []) in
      List.iter (fun (label, w') ->
          match check_sys label cn ns w' products with
          | `Ok -> Printf.printf "\nFAIL bridged %d: accepted %s\n" i label; exit 1
          | `Refused _ | `Unreadable _ ->
              Printf.printf "; %s: refused" label;
              (* the oracle must reject it as well, or it checks nothing *)
              (match oracle cn ns w' products with
               | () -> Printf.printf "\nFAIL bridged %d: the oracle accepts %s\n" i label; exit 1
               | exception Failure _ -> print_string " (oracle too)")) mutants;
      print_newline ())
    bridged;
  (* families (adoption design O6, step 3): three interleaved copies of [[4,2,2]], qubit 3 q + c; tau cycles the
     copies (shift=3); labels 2 s + o (labels=2) *)
  let il_text = String.concat "\n" [
    "codes:";
    "  Il422 [[12,6,2]]:";
    "    stab    X[0]X[3]X[6]X[9]"; "    stab    X[1]X[4]X[7]X[10]"; "    stab    X[2]X[5]X[8]X[11]";
    "    stab    Z[0]Z[3]Z[6]Z[9]"; "    stab    Z[1]Z[4]Z[7]Z[10]"; "    stab    Z[2]Z[5]Z[8]Z[11]";
    "    logX[0] X[0]X[3]"; "    logX[1] X[0]X[6]"; "    logX[2] X[1]X[4]"; "    logX[3] X[1]X[7]"; "    logX[4] X[2]X[5]"; "    logX[5] X[2]X[8]";
    "    logZ[0] Z[0]Z[6]"; "    logZ[1] Z[0]Z[3]"; "    logZ[2] Z[1]Z[7]"; "    logZ[3] Z[1]Z[4]"; "    logZ[4] Z[2]Z[8]"; "    logZ[5] Z[2]Z[5]" ] in
  let il = match (Qec_text_input.parse (il_text ^ "\n\nprogram[LogicData: 1, c: 0, ancilla: 0] (Il422[1] LogicData):\n  skip\n")).Qec_ast.codes with
    | [ c ] -> c | _ -> failwith "Il422" in
  Hashtbl.replace checks_of "Il422" (List.length il.stabs);
  let tau = { Qec_ast.yname = "tau"; ycode = "Il422"; yorder = 3; ystride = 2 } in
  let k = il.k in
  let sh = { Surgery_generator.perm = Array.init il.n (fun q -> Qec_ast.sym_cyc 3 q 1); order = 3
           ; label = Array.init (2 * k) (fun j -> if j < k then Qec_ast.sym_label 2 3 j 1 else k + Qec_ast.sym_label 2 3 (j - k) 1)
           ; sym_name = "tau"; stride = 2 } in
  let products = [ [ (Qppm_ast.Z, 0) ]; [ (Qppm_ast.Z, 2) ]; [ (Qppm_ast.Z, 4) ] ] in
  let b, _ = Surgery_generator.build_sym ~shift:sh ~name:"Orb" il products in
  let w = b.window in
  let text = file_for ~code_text:il_text ~sym:tau "Il422" w products in
  let has sub = let n = String.length sub in
    let rec go i = i + n <= String.length text && (String.sub text i n = sub || go (i + 1)) in go 0 in
  if not (has "ALL s < 3 . new") then (print_endline ("FAIL families: no family row\n" ^ text); exit 1);
  let f = Qec_text_input.parse text in
  let back = List.find_map (function Qec_ast.SPart p -> Some p | _ -> None) f.Qec_ast.fsurgery in
  if back <> Some w.part then (print_endline "FAIL families: the reader's expansion differs from the generated rows"; exit 1);
  (match admit f with
   | Ok () -> ()
   | Error m -> Printf.printf "FAIL families: refused: %s\n%s\n" m text; exit 1);
  let expect_refused label t = match admit (Qec_text_input.parse t) with
    | Ok () -> Printf.printf "FAIL families: accepted %s\n" label; exit 1
    | Error m -> Printf.printf "families: refused %s: %s\n" label m
    | exception Qec_text_input.Error m -> Printf.printf "families: refused %s (unreadable): %s\n" label m in
  let replace old next t = let n = String.length old in
    let rec go i = if i + n > String.length t then failwith ("absent: " ^ old)
      else if String.sub t i n = old then String.sub t 0 i ^ next ^ String.sub t (i + n) (String.length t - i - n)
      else go (i + 1) in go 0 in
  expect_refused "a symmetry whose label map is not the code's"
    (replace "symmetry tau of Il422 shift=3 labels=2" "symmetry tau of Il422 shift=3 labels=1" text);
  expect_refused "a symmetry that is not an automorphism of the code"
    (replace "    logZ[2] Z[1]Z[7]" "    logZ[2] Z[1]Z[4]Z[7]Z[10]Z[1]Z[7]" text);
  (* a part declared invariant whose second new check (not an orbit seed) is changed: the invariance check must
     refuse it, since A-S2 then checks seeds only *)
  let broken = { w.part with prows = List.mapi (fun i r -> match r with
      | Qec_ast.PrNew (neg, site, anc) when i = 2 -> Qec_ast.PrNew (neg, site, List.filter (fun x -> x <> List.hd anc) anc)
      | r -> r) w.part.prows } in
  let ptext = String.concat "\n" (Qec_print.surgery_decl_lines ~syms:[ tau ] (Qec_ast.SPart broken)) in
  let old_ptext = String.concat "\n" (Qec_print.surgery_decl_lines ~syms:[ tau ] (Qec_ast.SPart w.part)) in
  expect_refused "an invariant part with a changed non-seed new check" (replace old_ptext ptext text);
  Printf.printf "families: Il422 whole-orbit window printed as families, read back identical, certified; %d bytes as text\n"
    (String.length text - String.length il_text);
  (match Surgery_generator.generate ~name:"Bad" (code "FourTwoTwo") [ [ Qppm_ast.Z, 0 ]; [ Qppm_ast.X, 0 ] ] with
   | _ -> print_endline "FAIL: an anticommuting pair was generated"; exit 1
   | exception Surgery_generator.Refused m -> Printf.printf "refused an anticommuting pair: %s\n" m);
  print_endline "surgery generator: every generated window certified";
  match Array.to_list Sys.argv with
  | [ _; "--qec"; path ] ->
      let lp_text = codes_section path in
      let lp = match (Qec_text_input.parse (lp_text ^ "\n\nprogram[LogicData: 1, c: 0, ancilla: 0] (LP24[1] LogicData):\n  skip\n")).Qec_ast.codes with
        | [ c ] -> c | _ -> failwith "--qec: one declared code expected" in
      Hashtbl.replace checks_of lp.name (List.length lp.stabs);
      Printf.printf "%s: n=%d k=%d, %d checks\n%!" lp.name lp.n lp.k (List.length lp.stabs);
      let rows l lo hi = List.init (hi - lo) (fun i -> [ (l, lo + i) ]) in
      let cases = [
        "Z[0]", rows Qppm_ast.Z 0 1;
        "Z[0..8)", rows Qppm_ast.Z 0 8;
        "Z[0..64)", rows Qppm_ast.Z 0 64;
        "X[0..64)", rows Qppm_ast.X 0 64;
        "Z[2i]Z[2i+1], i<32", List.init 32 (fun i -> [ (Qppm_ast.Z, 2 * i); (Qppm_ast.Z, 2 * i + 1) ]);
        "Z[700..764)", rows Qppm_ast.Z 700 764 ] in
      List.iteri (fun i (label, products) ->
          let t0 = Sys.time () in
          match Surgery_generator.generate ~name:(Printf.sprintf "Lp%d" i) lp products with
          | exception Surgery_generator.Refused m -> Printf.printf "%s: generator refused: %s\n%!" label m
          | w ->
              let t1 = Sys.time () in
              let text = file_for ~gadget:true ~code_text:lp_text lp.name w products in
              let bys = List.length (List.filter (function Qec_ast.PrBy _ -> true | _ -> false) w.part.prows) in
              let maxw = List.fold_left (fun m r -> match r with Qec_ast.PrNew (_, _, l) -> max m (1 + List.length l) | _ -> m) 0 w.part.prows in
              (match Sys.getenv_opt "SURGERY_WINDOW_DUMP" with
               | Some d -> Out_channel.with_open_bin (Filename.concat d (Printf.sprintf "window%d.qec" i)) (fun oc -> output_string oc text)
               | None -> ());
              let verdict = match Qec_surgery_certificate.validate (Qec_text_input.parse text) with
                | Ok () -> "certified" | Error m -> "REFUSED: " ^ m | exception Qec_text_input.Error m -> "UNREADABLE: " ^ m in
              let t2 = Sys.time () in
              Printf.printf "%s: sites %d, ancilla %d, cokernel %d, by rows %d, max new-check weight %d, window text %d B; generate %.1f s, certify %.1f s, peak heap %d MB: %s\n%!"
                label w.part.psites w.part.pancilla w.part.pcokernel bys maxw
                (String.length text - String.length lp_text) (t1 -. t0) (t2 -. t1)
                ((Gc.quick_stat ()).Gc.top_heap_words * 8 / 1048576) verdict)
        cases
  | [ _; "--orbit"; path ] ->
      (* Y5: LP24 in the orbit basis (phase0/Y5_orbit_basis.py --codes PATH); sigma is the lift shift *)
      let text = codes_section path in
      let lp = match (Qec_text_input.parse (text ^ "\nprogram[LogicData: 1, c: 0, ancilla: 0] (LP24[1] LogicData):\n  skip\n")).Qec_ast.codes with
        | [ c ] -> c | _ -> failwith "--orbit: one declared code expected" in
      Hashtbl.replace checks_of lp.name (List.length lp.stabs);
      let ell = 91 and nfree = 16 in
      let k = lp.k in
      let perm = Array.init lp.n (fun q -> ell * (q / ell) + (q mod ell + 1) mod ell) in
      let lbl i = if i < nfree * ell then (i + nfree) mod (nfree * ell) else i in
      let label = Array.init (2 * k) (fun j -> if j < k then lbl j else k + lbl (j - k)) in
      let sh = { Surgery_generator.perm; order = ell; label; sym_name = "sigma"; stride = nfree } in
      let sigma = { Qec_ast.yname = "sigma"; ycode = lp.name; yorder = ell; ystride = nfree } in
      let orbit_products l os = List.concat_map (fun o -> List.init ell (fun s -> [ (l, nfree * s + o) ])) os in
      let cases = [
        "Z orbit 0 (seed weight 128)", orbit_products Qppm_ast.Z [ 0 ];
        "Z orbit 6 (seed weight 316)", orbit_products Qppm_ast.Z [ 6 ];
        "Z orbits 0-3", orbit_products Qppm_ast.Z [ 0; 1; 2; 3 ];
        "Z orbits 0-15 (all free)", orbit_products Qppm_ast.Z (List.init 16 (fun o -> o));
        "X orbit 0", orbit_products Qppm_ast.X [ 0 ];
        "X orbits 0-3", orbit_products Qppm_ast.X [ 0; 1; 2; 3 ] ] in
      let line_bytes row = (* bytes of one row as printed (a part holding that row alone, header excluded) *)
        let ls = Qec_print.surgery_decl_lines (Qec_ast.SPart { pname = "P"; pcode = "LP24"; psites = 0; pancilla = 0; pcokernel = 0; prows = [ row ]; pfamily = None }) in
        List.fold_left (fun acc l -> acc + String.length l + 1) 0 (List.tl ls) in
      (* SURGERY_ORBIT_CASES=i,j,..: run only those cases *)
      let wanted ci = match Sys.getenv_opt "SURGERY_ORBIT_CASES" with
        | None -> true
        | Some l -> List.mem (string_of_int ci) (String.split_on_char ',' l) in
      List.iteri (fun ci (label_txt, products) ->
          if wanted ci then
          let t0 = Sys.time () in
          match Surgery_generator.build_sym ~shift:sh ~name:(Printf.sprintf "Orb%d" ci) lp products with
          | exception Surgery_generator.Refused m -> Printf.printf "%s: generator refused: %s\n%!" label_txt m
          | _, None -> failwith "no symmetry returned"
          | b, Some ps ->
              let w = b.window in
              let t1 = Sys.time () in
              (* invariance of the literal rows under sigma *)
              let rows = w.part.prows in
              let lab_index = function (Qppm_ast.X, i) -> i | (_, i) -> k + i in
              let mapa l = List.sort compare (List.map (fun x -> ps.anc_perm.(x)) l) in
              let news = Array.of_list (List.filter_map (function Qec_ast.PrNew (_, Some (l, q), anc) -> Some (l, q, anc) | _ -> None) rows) in
              let ok = ref true in
              Array.iteri (fun i (l, q, anc) ->
                  let (l', q', anc') = news.(ps.pos.(i)) in
                  if l' <> l || q' <> perm.(q) || anc' <> mapa anc then ok := false) news;
              let deforms = List.filter_map (function Qec_ast.PrDeform (s, x) -> Some (s, x) | _ -> None) rows in
              List.iter (fun (s, x) -> if not (List.mem (ps.checks.(s), ps.anc_perm.(x)) deforms) then ok := false) deforms;
              let bys = List.filter_map (function Qec_ast.PrBy ([ li ], z) -> Some (lab_index li, z) | _ -> None) rows in
              let orbit_bys = List.filter (fun (j, _) -> label.(j) <> j) bys in
              List.iter (fun (j, z) -> if not (List.mem (label.(j), mapa z) bys) then ok := false) orbit_bys;
              (* family size: one seed per sigma-orbit of rows; fixed-label frame rows and the logical checks of fixed
                 labels stay literal *)
              let lit_bytes = List.fold_left (fun acc r -> acc + line_bytes r) 0 rows in
              let fam_bytes = List.fold_left (fun acc r -> match r with
                  | Qec_ast.PrNew _ | Qec_ast.PrDeform _ | Qec_ast.PrGives _ -> acc + (line_bytes r + 16) / ell
                  | Qec_ast.PrBy ([ li ], _) when label.(lab_index li) <> lab_index li -> acc + (line_bytes r + 16) / ell
                  | r -> acc + line_bytes r) 0 rows in
              let wtxt = file_for ~gadget:true ~code_text:text ~sym:sigma lp.name w products in
              let fam_text = String.length wtxt - String.length text in
              let verdict = match Qec_surgery_certificate.validate (Qec_text_input.parse wtxt) with
                | Ok () -> "certified" | Error m -> "REFUSED: " ^ m | exception Qec_text_input.Error m -> "UNREADABLE: " ^ m in
              let t2 = Sys.time () in
              let maxw = Array.fold_left (fun m (_, _, l) -> max m (1 + List.length l)) 0 news in
              Printf.printf "%s: |Q| %d, ancilla %d (logical checks %d), cokernel %d, by rows %d (%d in label orbits), max new-check weight %d; invariant under sigma: %b; part text literal %d B, as shift families about %d B, printed with families %d B; generate %.1f s, certify %.1f s: %s\n%!"
                label_txt w.part.psites w.part.pancilla (Array.length b.anc - Array.length b.anc + w.part.pancilla - List.length deforms)
                w.part.pcokernel (List.length bys) (List.length orbit_bys) maxw !ok lit_bytes fam_bytes fam_text (t1 -. t0) (t2 -. t1) verdict)
        cases
  | _ -> ()
