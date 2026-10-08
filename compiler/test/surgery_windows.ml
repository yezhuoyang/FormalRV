(* Whole-orbit windows of an affine progression (Surgery_windows.windows): equal to a brute-force oracle that
   enumerates the trips (the module itself never does), on the LP24 orbit shape and on small shapes, over
   strides, offsets, block crossings and partial blocks. *)
open Formalrv_compile

let check label value = if not value then (Printf.printf "FAIL surgery windows: %s\n" label; exit 1)

(* oracle: the products of the progression whose orbit (in its block) is hit at every label *)
let oracle (o : Surgery_windows.orbits) ~c ~a ~lo ~hi =
  let hit = Hashtbl.create 64 in
  for r = lo to hi - 1 do Hashtbl.replace hit (c + a * r) () done;
  let free = o.nfree * o.ell and total = ref 0 in
  let blocks = Hashtbl.create 8 in
  Hashtbl.iter (fun w () -> Hashtbl.replace blocks (w / o.k) ()) hit;
  Hashtbl.iter (fun b () ->
      for orbit = 0 to o.nfree - 1 do
        let whole = ref true in
        for s = 0 to o.ell - 1 do
          if not (Hashtbl.mem hit (o.k * b + orbit + o.nfree * s)) then whole := false
        done;
        if !whole then total := !total + o.ell
      done;
      ignore free) blocks;
  !total

(* `surgery_windows.exe PROGRAM.qppm PAPER_POINT.inputs [RUNBASE ...]`: the census of one addition
   qclaRunwayAddC(bits, gSep, pieceLen, lgPiece, RUNBASE, ancZone) per run base, at the paper point *)
let census_mode () =
  let read p = Artifact_io.read_file p in
  let file = Qppm_parse.parse_file (read Sys.argv.(1)) in
  let pp = List.filter_map (fun ln -> match String.split_on_char '=' ln with
      | [ k; v ] -> (match int_of_string_opt (String.trim v) with Some n -> Some (String.trim k, n) | None -> None)
      | _ -> None) (String.split_on_char '\n' (String.concat "\n" (String.split_on_char ',' (read Sys.argv.(2))))) in
  let get k = match List.assoc_opt k pp with Some v -> v | None -> failwith ("paper point: no " ^ k) in
  let o = { Surgery_windows.k = 1480; ell = 91; nfree = 16 } in
  let bases = match Array.to_list Sys.argv with _ :: _ :: _ :: rest when rest <> [] -> List.map int_of_string rest
                                           | _ -> [ get "wBase"; get "pBase" ] in
  let t0 = Sys.time () in
  let complete = Sys.getenv_opt "SURGERY_COMPLETE" <> None in
  if complete then print_endline "complete orbit sets only (the window's trips are contiguous)";
  let total = List.fold_left (fun acc base ->
      let c = Surgery_windows.census ~complete ~on_unresolved:(fun w -> Printf.printf "  unresolved: %s\n" w) ~globals:pp o file "qclaRunwayAddC"
          [ ("bits", get "bits"); ("gSep", get "gSep"); ("pieceLen", get "pieceLen"); ("lg", get "lgPiece");
            ("runBase", base); ("ancBase", get "ancZone") ] in
      Printf.printf "run base %d: %d products, %d in whole-orbit windows (%.1f %%), %d unresolved\n" base c.products
        c.in_windows (100. *. float c.in_windows /. float (max 1 c.products)) c.unresolved;
      Surgery_windows.add acc c) Surgery_windows.zero bases in
  let shapes = List.sort_uniq compare total.shapes in
  Printf.printf "addition (all run bases): %d products, %d in whole-orbit windows (%.1f %%); %d distinct window shapes (letter, first orbit, stride, orbits); %.2f s\n"
    total.products total.in_windows (100. *. float total.in_windows /. float (max 1 total.products)) (List.length shapes) (Sys.time () -. t0)

let () = if Array.length Sys.argv > 2 then (census_mode (); exit 0)

let () =
  let shapes = [ { Surgery_windows.k = 1480; ell = 91; nfree = 16 }; { k = 37; ell = 4; nfree = 8 };
                 { k = 20; ell = 3; nfree = 4 } ] in
  let cases = ref 0 in
  List.iter (fun (o : Surgery_windows.orbits) ->
      let reach = 3 * o.k in
      List.iter (fun a ->
          let step = max 1 (o.k / 7) in
          let c = ref 0 in
          while !c < reach do
            List.iter (fun (lo, len) ->
                let hi = lo + len in
                let got = Surgery_windows.window_products o ~c:!c ~a ~lo ~hi
                and want = if o.nfree mod a = 0 then oracle o ~c:!c ~a ~lo ~hi else 0 in
                incr cases;
                check (Printf.sprintf "k=%d c=%d a=%d [%d,%d): %d against oracle %d" o.k !c a lo hi got want) (got = want))
              [ (0, 0); (0, 1); (0, o.k / a); (1, o.k / a + 3); (0, 2 * o.k / a); (2, 3 * o.k / a); (0, o.nfree * o.ell / a) ];
            c := !c + step
          done) [ 1; 2; 3; 4; 8; 16 ]) shapes;
  (* the orbit sets are literal progressions: in a block covered whole by a stride-2 progression, 8 orbits *)
  let lp = { Surgery_windows.k = 1480; ell = 91; nfree = 16 } in
  (match Surgery_windows.windows lp ~c:1481 ~a:2 ~lo:0 ~hi:1000 with
   | [ w ] -> check "stride 2 over block 1 from label 1: orbits 1, 3, .., 15" (w.block = 1 && w.first_orbit = 1 && w.stride = 2 && w.count = 8)
   | ws -> check (Printf.sprintf "stride 2: one window, got %d" (List.length ws)) false);
  Printf.printf "surgery windows: %d progressions equal to the brute-force oracle; orbit sets literal\n" !cases
