(* `carry-fold` (Carry_fold, Cnot_conj) and `read-frames` (Read_frames), on a state vector.

   A small interpreter of `.qppm` runs the source and the folded adder on the same superposed input, each with
   its own random measurement outcomes, and asks that they end in the same state; it also runs each on basis
   inputs and reads the sum.  The fixture holds Gidney2025's adder gadgets as they stand. *)
open Formalrv_compile
open Qppm_ast

let checked = ref 0

let check name ok =
  if not ok then failwith ("carry fold: " ^ name);
  incr checked

open Qppm_sim

let source =
  let ic = open_in_bin "../fixtures/gidney_adder.qppm" in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let rec count_rots = function
  | App (a, b) -> count_rots a + count_rots b
  | ForRange (_, _, _, q) | Cond (_, q) | CondNot (_, q) -> count_rots q
  | Ite (_, a, b) -> max (count_rots a) (count_rots b)
  | PrepMagic (YPlus, _) -> 1
  | _ -> 0

let () =
  Random.init 20261101;
  let f = Qppm_parse.parse_file source in
  let folded, report = Carry_fold.apply f in
  check "the three adders are folded"
    (List.sort compare report.adders = [ "gidneyAddMeasured"; "gidneyAddNoCarry"; "gidneyCompare" ]);
  check "and none is skipped" (report.skipped = []);
  let body (x : qppm_file) n = (List.find (fun (d : gadget) -> d.gname = n) x.gadgets).gbody in
  check "the source cell is kept for its other callers"
    (body folded "gidneyInterior" = body f "gidneyInterior");
  (* a cell's rotations: a Y+ per quarter; the copy keeps one CNOT block of three *)
  check "a forward cell runs one CNOT block, not three cnots"
    (count_rots (body f "gidneyInterior") - count_rots (body folded "gidneyInterior__cf") = 4);
  check "a reverse cell runs one CNOT less"
    (count_rots (body f "gidneyMeasInteriorRev") - count_rots (body folded "gidneyMeasInteriorRev__cf") = 1);
  (* the CCZ consumption of the copy reads Z_a Z_c Z_anc *)
  let rec first_meas = function
    | App (a, b) -> ( match first_meas a with Some m -> Some m | None -> first_meas b)
    | Ite (_, a, _) -> first_meas a
    | MeasP (fs, _) -> Some fs
    | _ -> None
  in
  check "the next cell's CCZ product takes the carry's Z"
    (match first_meas (body folded "gidneyInterior__cf") with
    | Some [ a; c; anc ] -> a.kind = Z && c.kind = Z && anc.reg = Anc
    | _ -> false);
  (* the same state on every outcome *)
  let agree name args nd wires =
    let st0 = input nd wires in
    let a = copy st0 in
    run f a name args;
    for _ = 1 to 2 do
      let b = copy st0 in
      run folded b name args;
      check (Printf.sprintf "%s: same final state" name) (Float.abs (overlap a b -. 1.) < 1e-7);
      check (Printf.sprintf "%s: and no ancilla left" name) (b.bits = nd)
    done;
    check (Printf.sprintf "%s: the program does something" name) (Float.abs (overlap a st0 -. 1.) > 1e-3)
  in
  let abs n = List.concat_map (fun i -> [ 3 * i; (3 * i) + 1 ]) (List.init n Fun.id) in
  agree "gidneyAddNoCarry" [ 2; 0 ] 6 (abs 2);
  agree "gidneyAddNoCarry" [ 3; 0 ] 9 (abs 3);
  agree "gidneyAddMeasured" [ 2; 0 ] 6 (abs 2);
  agree "gidneyAddMeasured" [ 3; 0 ] 9 (abs 3);
  (* a comparison writes its output wire 3n+2 *)
  agree "gidneyCompare" [ 2; 0 ] 9 (abs 2 @ [ 8 ]);
  agree "gidneyCompare" [ 3; 0 ] 12 (abs 3 @ [ 11 ]);
  (* the cell with its CNOTs dropped and no images is another program *)
  let unimaged =
    let prefix, _, _ =
      Carry_fold.tail_block (Carry_fold.tokens (Carry_fold.list_of (body f "gidneyInterior")))
    in
    {
      folded with
      gadgets =
        List.map
          (fun (d : gadget) ->
            if d.gname = "gidneyInterior__cf" then { d with gbody = Carry_fold.rebuilt prefix } else d)
          folded.gadgets;
    }
  in
  let st0 = input 9 (abs 3) in
  let a = copy st0 and b = copy st0 in
  run f a "gidneyAddNoCarry" [ 3; 0 ];
  run unimaged b "gidneyAddNoCarry" [ 3; 0 ];
  check "and without the images the state differs" (Float.abs (overlap a b -. 1.) > 1e-3);
  (* the sum, on basis states, for every 2-bit input *)
  let bit v k = (v lsr k) land 1 in
  for a = 0 to 3 do
    for b = 0 to 3 do
      let idx = bit a 0 lor (bit b 0 lsl 1) lor (bit a 1 lsl 3) lor (bit b 1 lsl 4) in
      let st =
        { re = Array.init 64 (fun i -> if i = idx then 1. else 0.); im = Array.make 64 0.; bits = 6 }
      in
      run folded st "gidneyAddNoCarry" [ 2; 0 ];
      let s = (a + b) land 3 in
      let want = bit a 0 lor (bit s 0 lsl 1) lor (bit a 1 lsl 3) lor (bit s 1 lsl 4) in
      let p = (st.re.(want) *. st.re.(want)) +. (st.im.(want) *. st.im.(want)) in
      check (Printf.sprintf "%d + %d" a b) (Float.abs (p -. 1.) < 1e-7)
    done
  done;
  (* `read-frames` *)
  let g =
    "gadget r(i):\n"
    ^ String.concat "\n"
        (List.map
           (fun (k, a, r) ->
             Printf.sprintf
               "  prepare |Y+> -> anc[%d]\n\
               \  measure %s q[i] Z anc[%d] -> m[%d]\n\
               \  measure X anc[%d] -> m[%d]\n\
               \  when m[%d]:\n\
               \    frame %s q[i]\n\
               \  when m[%d]:\n\
               \    frame %s q[i]"
               a k a r a (r + 1) r k (r + 1) k)
           [ ("Z", 0, 0); ("X", 1, 2); ("Z", 2, 4) ])
    ^ "\n  measure Z q[i] -> c[0]\n"
  in
  let rf = Qppm_parse.parse_file g in
  check "read-frames: the window as written does not reset"
    (Measurement_lowering.match_reset_read (Carry_fold.list_of (List.hd rf.gadgets).gbody) = None);
  let rf', n = Read_frames.apply rf in
  check "read-frames: one readout" (n = 1);
  let items = Carry_fold.list_of (List.hd rf'.gadgets).gbody in
  check "read-frames: reset-read takes the first frame"
    (Measurement_lowering.match_reset_read (List.filteri (fun k _ -> k < 17) items) <> None);
  let st0 = input 1 [ 0 ] in
  let a = copy st0 and b = copy st0 in
  run rf a "r" [ 0 ];
  run rf' b "r" [ 0 ];
  check "read-frames: a read value stays" (b.bits = 1 && a.bits = 1);
  let guarded = g ^ "  when c[0]:\n    frame X q[i]\n" in
  check "read-frames: a readout with its own correction is left alone"
    (snd (Read_frames.apply (Qppm_parse.parse_file guarded)) = 0);
  Printf.printf "carry fold: %d checks\n" !checked
