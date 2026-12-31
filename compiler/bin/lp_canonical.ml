(* lp_canonical: the canonical logical basis of a lifted-product code LP_l(A, A†) (Lp_canonical; arXiv:2607.28605v2).

   usage: lp_canonical report SEED [--pivots a,b,..]
            the criterion on the exact seed, as JSON: every admissible pivot choice with its canonical codeword
            weights, the chosen one, the counts of canonical and residual pairs, the soundness data
          lp_canonical emit SEED --name CODE --d D [--pivots a,b,..] [--symmetry NAME] -o OUT.qec
            the code as a `.qec` codes declaration (canonical labels first, one shift orbit per grid cell, then
            the residual pairs) with an extraction program, in the form of the CainXu2026Codes components; the
            block is validated by Code.check_wf before it is written. D is the declaration's distance field,
            which this tool does not establish
          lp_canonical relate SEED --name CODE --d D [--pivots a,b,..] --against FILE.qec [--code NAME]
            the canonical basis written in the declared basis of FILE (same checks), as JSON

   SEED is one of Lp_canonical.named. *)
open Formalrv_compile

let () = Refusal.report_uncaught "lp_canonical"

let () =
  let args = Array.to_list Sys.argv in
  let get k =
    let rec go = function a :: v :: _ when a = k -> Some v | _ :: r -> go r | [] -> None in
    go args
  in
  let ints v = List.map int_of_string (List.filter (( <> ) "") (String.split_on_char ',' v)) in
  let jlist f l = "[" ^ String.concat ", " (List.map f l) ^ "]" in
  let ji = jlist string_of_int in
  let usage () =
    prerr_endline
      "usage: lp_canonical report|emit|relate SEED [--name CODE --d D] [--pivots a,b,..] [--symmetry NAME] \
       [--against FILE.qec [--code NAME]] [-o OUT.qec]";
    exit 2
  in
  match args with
  | _ :: cmd :: seed :: _ -> (
      try
        let s = Lp_canonical.find_named seed in
        let pivots = Option.map ints (get "--pivots") in
        let weights c = List.mapi (fun i _ -> Lp_canonical.codeword_weight c i) c.Lp_canonical.info in
        let canonical () =
          match Lp_canonical.canonical ?pivots s with
          | Ok c -> c
          | Error m ->
              prerr_endline m;
              exit 1
        in
        let block c =
          let name = match get "--name" with Some n -> n | None -> failwith "--name CODE is required" in
          let d = match get "--d" with Some d -> int_of_string d | None -> failwith "--d D is required" in
          let b = Lp_canonical.block ~name ~d c in
          let r = Code.check_wf b in
          if not r.Code.wf_ok then (
            List.iter prerr_endline r.Code.wf_notes;
            failwith "the canonical block is not well formed");
          b
        in
        match cmd with
        | "report" -> (
            let m = Lp_canonical.rows_ s and n = Lp_canonical.cols_ s in
            let adm = Lp_canonical.admissible s in
            let hx, hz = Lp_canonical.checks s in
            let wmax a = Array.fold_left (fun acc r -> max acc (List.length r)) 0 a in
            Printf.printf "{\n  \"seed\": \"%s\", \"lift\": %d, \"rows\": %d, \"columns\": %d,\n"
              s.Lp_canonical.sname s.Lp_canonical.l m n;
            Printf.printf "  \"qubits\": %d, \"x_checks\": %d, \"z_checks\": %d, \"check_weight_max\": %d,\n"
              (Lp_canonical.qubits s) (Array.length hx) (Array.length hz)
              (max (wmax hx) (wmax hz));
            Printf.printf "  \"pivot_choices\": %d, \"admissible\": %s,\n"
              (List.length (Lp_canonical.combinations m (List.init n Fun.id)))
              (jlist
                 (fun c ->
                   Printf.sprintf "{\"pivots\": %s, \"codeword_weights\": %s}" (ji c.Lp_canonical.pivots)
                     (ji (weights c)))
                 adm);
            match Lp_canonical.canonical ?pivots s with
            | Error why ->
                Printf.printf "  \"canonical\": false, \"reason\": \"%s\"\n}\n" (String.escaped why)
            | Ok c ->
                let snd = Lp_canonical.soundness c in
                let res = Lp_canonical.residual c in
                let rw = List.map (fun (x, z) -> max (List.length x) (List.length z)) res in
                Printf.printf
                  "  \"canonical\": true, \"rank_BA\": %d, \"rows_BA\": %d, \"pivot_block_invertible\": %b,\n"
                  c.Lp_canonical.rank_a (m * s.Lp_canonical.l) c.Lp_canonical.full;
                Printf.printf "  \"pivots\": %s, \"information_columns\": %s, \"codeword_weights\": %s,\n"
                  (ji c.Lp_canonical.pivots) (ji c.Lp_canonical.info)
                  (ji (weights c));
                Printf.printf
                  "  \"canonical_pairs\": %d, \"residual_pairs\": %d, \"k\": %d, \"residual_weight_max\": %d,\n"
                  (Lp_canonical.canonical_count c) (List.length res)
                  (Lp_canonical.canonical_count c + List.length res)
                  (List.fold_left max 0 rw);
                Printf.printf "  \"gamma_A\": %s, \"lambda_lower_bound\": %d, \"lambda_exhibited\": %d\n}\n"
                  (match snd.Lp_canonical.gamma with Some g -> string_of_int g | None -> "null")
                  snd.Lp_canonical.lambda_lower snd.Lp_canonical.lambda_witness)
        | "emit" ->
            let c = canonical () in
            let b = block c in
            let out = match get "-o" with Some o -> o | None -> failwith "-o OUT.qec is required" in
            let checks = List.length b.Code.stabs in
            let buf = Buffer.create (1 lsl 20) in
            Buffer.add_string buf "params rounds\nwitness rounds=1\ncodes:\n";
            List.iter
              (fun l ->
                Buffer.add_string buf l;
                Buffer.add_char buf '\n')
              (Qec_print.code_lines b);
            let sym = Option.value ~default:"sigma" (get "--symmetry") in
            List.iter
              (fun l ->
                Buffer.add_string buf l;
                Buffer.add_char buf '\n')
              (Qec_print.surgery_decl_lines
                 (Qec_ast.SSym (Lp_canonical.symmetry ~name:sym ~code:b.Code.name c)));
            Printf.bprintf buf "program[LogicData: 1, c: 0, ancilla: %d*rounds] (%s[1] LogicData):\n" checks
              b.Code.name;
            Printf.bprintf buf
              "  extract LogicData[0][0] rounds=rounds using ancilla[0,%d*rounds) -> syndrome[0,%d*rounds)\n"
              checks checks;
            Printf.bprintf buf "  decode rounds=rounds syndrome[0,%d*rounds)\n" checks;
            let oc = open_out_bin out in
            Buffer.output_buffer oc buf;
            close_out oc;
            Printf.printf "%s: %s [[%d,%d,%d]], %d checks, %d canonical and %d residual pairs, pivots {%s}\n"
              out b.Code.name b.Code.n b.Code.k b.Code.d checks (Lp_canonical.canonical_count c)
              (b.Code.k - Lp_canonical.canonical_count c)
              (String.concat "," (List.map string_of_int c.Lp_canonical.pivots))
        | "relate" ->
            let c = canonical () in
            let b = block c in
            let path =
              match get "--against" with Some p -> p | None -> failwith "--against FILE.qec is required"
            in
            let text = Artifact_io.read_file path in
            let codes =
              try (Qec_text_input.parse text).Qec_ast.codes
              with _ -> fst (Qec_text_input.parse_catalog text)
            in
            let other =
              match get "--code" with
              | Some nm -> (
                  match List.find_opt (fun (x : Code.block) -> x.Code.name = nm) codes with
                  | Some x -> x
                  | None -> failwith ("no code " ^ nm))
              | None -> (
                  match codes with
                  | [ x ] -> x
                  | _ -> failwith "--code NAME is required: the file declares several codes")
            in
            let key (o : Code.oper) = (Code.uniform_kind o, List.sort compare (Code.support o)) in
            let same_checks =
              List.sort compare (List.map key b.Code.stabs)
              = List.sort compare (List.map key other.Code.stabs)
            in
            let tz, tx = Lp_canonical.relation other b in
            let k = b.Code.k in
            (* the change of basis is symplectic: tx . tz^T = identity over F2 *)
            let dense rows = Array.map (Surgery_algebra.bits_of k) rows in
            let dz = dense tz and dx = dense tx in
            let symplectic = ref true in
            for i = 0 to k - 1 do
              for j = 0 to k - 1 do
                if Surgery_algebra.dot dx.(i) dz.(j) <> if i = j then 1 else 0 then symplectic := false
              done
            done;
            let kc = Lp_canonical.canonical_count c in
            let stride = Lp_canonical.grid c * Lp_canonical.grid c and l = s.Lp_canonical.l in
            let wts rows lo hi = List.init (hi - lo) (fun i -> List.length rows.(lo + i)) in
            let stat l = (List.fold_left min max_int l, List.fold_left max 0 l, List.fold_left ( + ) 0 l) in
            let cz = stat (wts tz 0 kc) and cx = stat (wts tx 0 kc) in
            (* shift covariance of the relation on the orbit labels: row (label + stride) is row (label) with every
                 orbit label of the other basis advanced by its own stride, fixed labels kept *)
            let ostride, oorbit =
              match
                List.find_map
                  (function
                    | Qec_ast.SSym y when y.Qec_ast.ycode = other.Code.name ->
                        Some (y.Qec_ast.ystride, y.Qec_ast.ystride * y.Qec_ast.yorder)
                    | _ -> None)
                  (try (Qec_text_input.parse text).Qec_ast.fsurgery
                   with _ -> snd (Qec_text_input.parse_catalog text))
              with
              | Some x -> x
              | None -> (0, 0)
            in
            let advance j = if j < oorbit then (j + ostride) mod oorbit else j in
            let covariant rows =
              ostride > 0
              && List.for_all
                   (fun i ->
                     List.sort compare (List.map advance rows.(i))
                     = List.sort compare rows.((i + stride) mod (stride * l)))
                   (List.init kc Fun.id)
            in
            let into_fixed rows =
              List.length
                (List.filter (fun i -> List.exists (fun j -> j >= oorbit) rows.(i)) (List.init kc Fun.id))
            in
            let a1, a2, a3 = cz and b1, b2, b3 = cx in
            Printf.printf
              "{\n\
              \  \"canonical\": \"%s\", \"declared\": \"%s\", \"same_checks\": %b, \"k\": %d, \
               \"canonical_pairs\": %d,\n"
              b.Code.name other.Code.name same_checks k kc;
            Printf.printf "  \"symplectic\": %b,\n" !symplectic;
            Printf.printf "  \"canonical_Z_in_declared_Z\": {\"min\": %d, \"max\": %d, \"mean\": %.1f},\n" a1
              a2
              (float a3 /. float kc);
            Printf.printf "  \"canonical_X_in_declared_X\": {\"min\": %d, \"max\": %d, \"mean\": %.1f},\n" b1
              b2
              (float b3 /. float kc);
            (* the weights of the two bases' rows: the canonical labels of this basis, every label of the other *)
            let weights (rows : Code.oper list) lo hi =
              let w1, w2, w3 =
                stat
                  (List.filteri
                     (fun i _ -> i >= lo && i < hi)
                     (List.map (fun o -> List.length o.Code.sites) rows))
              in
              Printf.sprintf "{\"min\": %d, \"max\": %d, \"mean\": %.1f}" w1 w2 (float w3 /. float (hi - lo))
            in
            Printf.printf "  \"canonical_row_weight\": {\"Z\": %s, \"X\": %s},\n" (weights b.Code.log_z 0 kc)
              (weights b.Code.log_x 0 kc);
            Printf.printf "  \"declared_row_weight\": {\"Z\": %s, \"X\": %s},\n"
              (weights other.Code.log_z 0 k) (weights other.Code.log_x 0 k);
            Printf.printf "  \"declared_orbit_labels\": %d, \"declared_fixed_labels\": %d,\n" oorbit
              (k - oorbit);
            Printf.printf "  \"shift_covariant\": {\"Z\": %b, \"X\": %b},\n" (covariant tz) (covariant tx);
            Printf.printf "  \"canonical_rows_with_a_fixed_label\": {\"Z\": %d, \"X\": %d}\n}\n"
              (into_fixed tz) (into_fixed tx);
            if not (same_checks && !symplectic) then exit 1
        | _ -> usage ()
      with Lp_canonical.Refused m | Failure m ->
        prerr_endline ("lp_canonical: " ^ m);
        exit 1)
  | _ -> usage ()
