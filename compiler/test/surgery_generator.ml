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

(* A window as a program: either the statements in the program body, or (~gadget:true) one gadget holding them
   and a program that calls it, so that the staged compiler sees a call (form asked for by its owner). *)
let window_text ~gadget code_text code_name ns decl sys prods a t =
  let body = [
    Printf.sprintf "alloc ancilla[0,%d)" a;
    Printf.sprintf "%s W = surgery %s on %s with ancilla[0,%d) -> c[0,%d) commuting=proved distinct=proved" sys prods
      (String.concat ", " (List.init ns (fun s -> Printf.sprintf "LogicData[%d]" s))) a t;
    Printf.sprintf "extract surgery W rounds=2 using ancilla[0,%d) -> syndrome[0,%d)" a a;
    Printf.sprintf "%s = split W -> c[%d,%d)" prods t (t + a) ] in
  let indent l = List.map (fun s -> "  " ^ s) l in
  let frame = Printf.sprintf "[LogicData: %d, c: %d, ancilla: %d]" ns (t + a) a in
  String.concat "\n" ([ code_text; decl; "" ]
    @ (if gadget then
         (Printf.sprintf "gadget surgeryWindow%s(rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, %s[%d] LogicData):" frame code_name ns
          :: indent body)
         @ [ ""; Printf.sprintf "program%s (%s[%d] LogicData):" frame code_name ns; "  surgeryWindow(0, 0, 0, 0, 0, LogicData)" ]
       else (Printf.sprintf "program%s (%s[%d] LogicData):" frame code_name ns :: indent body))
    @ [ "" ])

let file_for ?(gadget = false) ?(code_text = code_text) code_name (w : Surgery_generator.window) (products : (Qppm_ast.pkind * int) list list) =
  let decl = String.concat "\n" (Qec_print.surgery_decl_lines (Qec_ast.SPart w.part) @ Qec_print.surgery_decl_lines (Qec_ast.SSystem w.system)) in
  let target ops = String.concat " " (List.map (fun (l, i) -> Printf.sprintf "%s[LogicData[0][%d]]" (Qppm_ast.pkind_pretty l) i) ops) in
  window_text ~gadget code_text code_name 1 decl w.system.sname (String.concat " & " (List.map target products))
    w.part.pancilla (List.length products)

let () =
  let codes = (Qec_text_input.parse (code_text ^ "\n\nprogram[LogicData: 1, c: 0, ancilla: 0] (FourTwoTwo[1] LogicData):\n  skip\n")).Qec_ast.codes in
  let code name = List.find (fun (c : Code.block) -> c.name = name) codes in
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
      (match Qec_surgery_certificate.validate (Qec_text_input.parse (file_for ~gadget:true cn w products)) with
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
    window_text ~gadget code_text cn ns decl w.bsystem.sname (String.concat " & " (List.map target products)) a (List.length products) in
  let verdict_of text =
    match Qec_surgery_certificate.validate (Qec_text_input.parse text) with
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
  (match Surgery_generator.generate ~name:"Bad" (code "FourTwoTwo") [ [ Qppm_ast.Z, 0 ]; [ Qppm_ast.X, 0 ] ] with
   | _ -> print_endline "FAIL: an anticommuting pair was generated"; exit 1
   | exception Surgery_generator.Refused m -> Printf.printf "refused an anticommuting pair: %s\n" m);
  print_endline "surgery generator: every generated window certified";
  match Array.to_list Sys.argv with
  | [ _; "--qec"; path ] ->
      (* the declared codes section of FILE: "codes:" and its indented rows *)
      let lines = String.split_on_char '\n' (Formalrv_compile.Artifact_io.read_file path) in
      let rec from = function [] -> [] | l :: r -> if String.trim l = "codes:" then l :: body r else from r
      and body = function l :: r when String.length l > 0 && (l.[0] = ' ' || l.[0] = '\t') -> l :: body r | _ -> [] in
      let lp_text = String.concat "\n" (List.map (fun l -> let n = String.length l in
          if n > 0 && l.[n - 1] = '\r' then String.sub l 0 (n - 1) else l) (from lines)) in
      let lp = match (Qec_text_input.parse (lp_text ^ "\n\nprogram[LogicData: 1, c: 0, ancilla: 0] (LP24[1] LogicData):\n  skip\n")).Qec_ast.codes with
        | [ c ] -> c | _ -> failwith "--qec: one declared code expected" in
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
  | _ -> ()
