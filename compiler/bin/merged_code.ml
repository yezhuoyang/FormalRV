(* merged_code: build the gauging merged code for one logical of a declared CSS code and report what is
   checked exactly (commutation, the Gauss product, the logical count) and what is only estimated (distance
   upper bounds).  A probe (Merged_code); nothing reads its output.

   usage: merged_code --codes-from FILE.qec --code NAME --logical X|Z INDEX [--lighten T] [--expand R] [--write OUT.qec [--d D] [--rounds R]]
                      [--trials T] [--seed S] *)
open Formalrv_compile

let () = Refusal.report_uncaught "merged_code"

let () =
  let args = Array.to_list Sys.argv in
  let get k =
    let rec go = function a :: v :: _ when a = k -> Some v | _ :: r -> go r | [] -> None in
    go args
  in
  let int k d = match get k with Some v -> int_of_string v | None -> d in
  match (get "--codes-from", get "--code", get "--logical") with
  | Some path, Some name, Some kind ->
      let rec after = function
        | "--logical" :: _ :: i :: _ -> int_of_string i
        | _ :: r -> after r
        | [] -> 0
      in
      let index = after args in
      let text = Artifact_io.read_file path in
      let codes =
        try (Qec_text_input.parse text).Qec_ast.codes with _ -> fst (Qec_text_input.parse_catalog text)
      in
      let b =
        match List.find_opt (fun (c : Code.block) -> c.Code.name = name) codes with
        | Some b -> b
        | None -> failwith ("no code " ^ name)
      in
      let kind =
        match kind with "X" -> Merged_code.KX | "Z" -> Merged_code.KZ | _ -> failwith "--logical X|Z"
      in
      let c = Merged_code.of_block b in
      let t0 = Unix.gettimeofday () in
      let l0 = Merged_code.logical b kind index in
      let l =
        if int "--lighten" 0 > 0 then
          Merged_code.lighten ~trials:(int "--lighten" 0) ~seed:(int "--seed" 1) c kind l0
        else l0
      in
      Printf.printf "code %s [[%d,%d,%d]]: %d X checks, %d Z checks, check weight <= %d\n" name b.Code.n
        b.Code.k b.Code.d (Array.length c.Merged_code.hx) (Array.length c.Merged_code.hz)
        (max (Merged_code.max_weight c.Merged_code.hx) (Merged_code.max_weight c.Merged_code.hz));
      Printf.printf "logical %s[%d]: weight %d declared, %d measured\n%!"
        (if kind = Merged_code.KX then "X" else "Z")
        index (List.length l0) (List.length l);
      let m = Merged_code.gauge ~expand:(int "--expand" 0) ~seed:(int "--seed" 1) c kind l in
      let mc = m.Merged_code.code in
      Printf.printf
        "graph: %d vertices, %d edges (%d pairing, %d joining, %d expansion), %d flux checks, longest cycle %d\n\
         %!"
        (Array.length m.Merged_code.vertices)
        (Array.length m.Merged_code.edges) m.Merged_code.pairing_edges m.Merged_code.joining_edges
        m.Merged_code.expansion_edges m.Merged_code.flux m.Merged_code.cycle_weight_max;
      let hlo, hhi = Merged_code.expansion_bounds m in
      Printf.printf "graph expansion h(G): at least %.3f (lambda_2/2), at most %.3f (a sweep cut)\n%!" hlo hhi;
      Printf.printf
        "merged code: %d qubits (+%d), %d X checks, %d Z checks, check weight <= %d, qubit degree <= %d\n%!"
        mc.Merged_code.n (mc.Merged_code.n - c.Merged_code.n) (Array.length mc.Merged_code.hx)
        (Array.length mc.Merged_code.hz)
        (max (Merged_code.max_weight mc.Merged_code.hx) (Merged_code.max_weight mc.Merged_code.hz))
        (Merged_code.qubit_degree mc);
      Printf.printf "checked: X and Z checks commute: %b; Gauss product is the logical: %b\n%!"
        (Merged_code.commutes mc)
        (Merged_code.gauss_product m kind = l);
      let k0 = Merged_code.logicals c and k1 = Merged_code.logicals mc in
      Printf.printf "checked: logical qubits %d -> %d (expected %d)\n%!" k0 k1 (k0 - 1);
      (match get "--write" with
      | Some out ->
          let text =
            Merged_code.to_qec ~name:(name ^ "M") ~d:(int "--d" b.Code.d)
              ~rounds:(int "--rounds" (((2 * b.Code.d) + 2) / 3))
              b m kind index
          in
          Out_channel.with_open_bin out (fun oc -> output_string oc text);
          Printf.printf "wrote %s (the merged code and a program extracting it `rounds` times)\n%!" out
      | None -> ());
      let trials = int "--trials" 0 in
      if trials > 0 then begin
        let show = function Some w -> string_of_int w | None -> "none found" in
        let du c k = Merged_code.distance_upper ~trials ~seed:(int "--seed" 1) c k in
        Printf.printf
          "estimated (upper bounds, %d random information sets): code X %s, Z %s; merged X %s, Z %s\n%!"
          trials
          (show (du c Merged_code.KX))
          (show (du c Merged_code.KZ))
          (show (du mc Merged_code.KX))
          (show (du mc Merged_code.KZ))
      end;
      Printf.printf "%.1f s\n" (Unix.gettimeofday () -. t0)
  | _ ->
      prerr_endline
        "usage: merged_code --codes-from FILE.qec --code NAME --logical X|Z INDEX [--lighten T] [--expand R] \
         [--write OUT.qec [--d D] [--rounds R]] [--trials T] [--seed S]";
      exit 2
