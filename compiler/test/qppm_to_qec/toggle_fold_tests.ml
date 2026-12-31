(* `toggle-fold` (Toggle_fold): CX(c -> t); H t; M(Z_t) -> s; ... becomes H t; M(Z_t) -> s, with frame Z_c^s.

   Checked: on a state vector, for every outcome and with a spectator, the two sides agree and without the
   frame they do not; on a .qppm body the window folds, a CNOT whose target is not the one read stays, and
   so does a CNOT followed by anything else. *)
open Formalrv_compile
open Qppm_ast

let checked = ref 0

let check name ok =
  if not ok then failwith ("toggle fold: " ^ name);
  incr checked

let statevector_identity ~frame =
  (* qubits c = bit 0, t = bit 1, y = bit 2 *)
  let module C = Complex in
  let dim = 8 in
  let bit v i = (i lsr v) land 1 in
  let cx c t st = Array.init dim (fun i -> if bit c i = 1 then st.(i lxor (1 lsl t)) else st.(i)) in
  let z v st = Array.mapi (fun i a -> if bit v i = 1 then C.neg a else a) st in
  let h v st =
    let r = { C.re = sqrt 0.5; im = 0. } in
    Array.init dim (fun i ->
        let j = i lxor (1 lsl v) in
        let a, b = if bit v i = 0 then (st.(i), st.(j)) else (st.(j), C.neg st.(i)) in
        C.mul r (C.add a b))
  in
  let project v value st = Array.mapi (fun i a -> if bit v i = value then a else C.zero) st in
  let close a b =
    let nrm v = sqrt (Array.fold_left (fun m x -> m +. C.norm2 x) 0. v) in
    let na = nrm a and nb = nrm b in
    if na < 1e-9 || nb < 1e-9 then na < 1e-9 && nb < 1e-9
    else
      let ip = Array.fold_left C.add C.zero (Array.map2 (fun x y -> C.mul (C.conj x) y) a b) in
      Float.abs ((C.norm ip /. (na *. nb)) -. 1.) < 1e-9
  in
  let st0 =
    Array.init dim (fun i ->
        { C.re = float_of_int (((i * 7) + 3) mod 11) -. 5.; im = float_of_int (((i * 5) + 1) mod 7) -. 3. })
  in
  List.for_all
    (fun s ->
      let before = project 1 s (h 1 (cx 0 1 st0)) in
      let after = project 1 s (h 1 st0) in
      let after = if frame && s = 1 then z 0 after else after in
      close before after)
    [ 0; 1 ]

let () =
  check "the fold keeps the state on every outcome" (statevector_identity ~frame:true);
  check "and the frame is needed" (not (statevector_identity ~frame:false));
  let q k i = { reg = Q; kind = k; qubit = Gexpr.Lit i; sel = None }
  and a k i = { reg = Anc; kind = k; qubit = Gexpr.Lit i; sel = None } in
  let m i = { creg = M; cidx = Gexpr.Lit i } in
  (* a quarter rotation of P, record base r, ancilla n: with its frame when [closed] *)
  let quarter ps n r ~closed =
    [
      PrepMagic (YPlus, Gexpr.Lit n);
      MeasP (ps @ [ a Z n ], m r);
      MeasP ([ a X n ], m (r + 1));
      Cond (m r, FrameP ps);
      Cond (m (r + 1), FrameP ps);
    ]
    @ if closed then [ FrameP ps ] else []
  in
  let cx c t n r =
    quarter [ q Z c; q X t ] n r ~closed:false
    @ quarter [ q Z c ] (n + 1) (r + 2) ~closed:true
    @ quarter [ q X t ] (n + 2) (r + 4) ~closed:true
  in
  let h_read t n r =
    let rot k n r =
      [
        PrepMagic (YPlus, Gexpr.Lit n);
        MeasP ([ q k t; a Z n ], m r);
        MeasP ([ a X n ], m (r + 1));
        Cond (m r, FrameP [ q k t ]);
        Cond (m (r + 1), FrameP [ q k t ]);
      ]
    in
    rot Z n r
    @ rot X (n + 1) (r + 2)
    @ rot Z (n + 2) (r + 4)
    @ [
        MeasP ([ q Z t ], { creg = C; cidx = Gexpr.Lit 0 });
        Cond ({ creg = C; cidx = Gexpr.Lit 0 }, FrameP [ q X t ]);
      ]
  in
  let body l = seq_all l in
  let file b = { empty_file with gadgets = [ { gname = "g"; gparams = []; gbody = body b } ] } in
  let folded b = snd (Toggle_fold.apply (file b)) in
  check "matcher: the CNOT idiom" (Fused_two_qubit.match_fused (cx 0 1 0 0) <> None);
  check "matcher: the X read" (Measurement_lowering.match_reset_read (h_read 1 3 6) <> None);
  check "the window folds" (folded (cx 0 1 0 0 @ h_read 1 3 6) = 1);
  check "a read of another wire does not" (folded (cx 0 1 0 0 @ h_read 2 3 6) = 0);
  check "a CNOT alone does not" (folded (cx 0 1 0 0) = 0);
  check "a loop's body folds"
    (folded [ ForRange ("i", Gexpr.Lit 0, Gexpr.Lit 2, body (cx 0 1 0 0 @ h_read 1 3 6)) ] = 1);
  let out, _ = Toggle_fold.apply (file (cx 0 1 0 0 @ h_read 1 3 6)) in
  let rec frames_z_on0 = function
    | App (a, b) -> frames_z_on0 a || frames_z_on0 b
    | Cond ({ creg = C; _ }, b) -> frames_z_on0 b
    | FrameP [ f ] -> f.kind = Z && f.qubit = Gexpr.Lit 0
    | _ -> false
  in
  check "the readout's branch frames Z on the control" (frames_z_on0 (List.hd out.gadgets).gbody);
  Printf.printf "ok   toggle fold: %d checks\n" !checked
