(* A factor that a record selects (`Z data[0]^c[1]`) is a part of no gate.  Every gate that the options recognise is
   written out, each of its factors is selected in turn, and the option must then leave the program as it is: taken for
   the gate, the program would apply the factor on every shot. *)
open Formalrv_compile
open Gexpr
open Qppm_ast
open Optional_passes

let selector = { creg = C; cidx = Lit 50 }

(* the program with its factor number [k] selected, and the number of its factors *)
let with_selected k p =
  let seen = ref 0 in
  let factor f =
    incr seen;
    if !seen = k + 1 then { f with sel = Some selector } else f
  in
  let rec go = function
    | App (a, b) ->
        let a = go a in
        App (a, go b)
    | MeasP (fs, c) -> MeasP (List.map factor fs, c)
    | FrameP fs -> FrameP (List.map factor fs)
    | p -> map_bodies go p
  in
  let p = go p in
  (p, !seen)

let lowered rules backend body =
  let file =
    {
      empty_file with
      params = [ "T" ];
      prog_qubits = Some (Lit 5);
      prog_bits = Some (Lit 64);
      prog_body = Some (App (Meas (Lit 4, selector.cidx), body));
    }
  in
  List.iter (fun rule -> rule.cell := true) rules;
  Fun.protect
    ~finally:(fun () -> List.iter (fun rule -> rule.cell := false) rules)
    (fun () ->
      Qec_print.render (Qec_lowering.compile_with backend (Code.resolve ~declared:[] "surface" 3) file).file)

let rotations r =
  let body, _, _ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) r in
  body

let circuit gates = Passes.to_ppm (List.fold_left (fun p g -> Prog.CSeq (p, g)) Prog.CSkip gates)
let cx c t = Prog.CCXg (Lit c, Lit t)
let h q = Prog.CH (Lit q)

(* a CNOT from wire 0 onto each wire that a bit of a table entry selects *)
let fan =
  let gate, _, _ =
    Ppmc.rots_to_ppm_from
      (Mul (Var "j", Lit 3))
      (Mul (Var "j", Lit 6))
      (Ppmc.cx_rots_sym (Lit 0) (Add (Lit 1, Var "j")))
  in
  ForRange ("j", Lit 0, Lit 3, Ite (PTestBit (Arr ("T", Lit 0), Var "j"), gate, Nop))

let read_and_reset = circuit [ h 0; Prog.CMeasure (Lit 0, Lit 0); Prog.CCif (Lit 0, Prog.CX_ (Lit 0)) ]

(* A quarter turn on either side of a Toffoli may be another gate's: the rule then takes the Toffoli without it.  So
   the factors of the first and of the last quarter turn, five each, are left out. *)
let gates =
  [
    ("CNOT", [ fuse_cx ], 0, rotations (Ppmc.cx_rots_sym (Lit 0) (Lit 1)));
    ("CZ", [ fuse_cz ], 0, rotations (Ppmc.cp_rung_sym (Lit 0) (Lit 0) (Lit 1)));
    ("CNOTs from one control", [ fuse_cx_pair ], 0, circuit [ cx 2 1; cx 2 0 ]);
    ("H CNOT H", [ fuse_hcxh ], 0, circuit [ h 1; cx 0 1; h 1 ]);
    ("H", [ fuse_h ], 0, circuit [ h 0 ]);
    ("CCZ", [ fuse_ccz ], 0, rotations (Ppmc.ccz_rots_sym (Lit 0) (Lit 1) (Lit 2)));
    ("Toffoli", [ fuse_toffoli ], 5, circuit [ Prog.CCCX (Lit 0, Lit 1, Lit 2) ]);
    ("read and reset", [ reset_read; reset_read_transported ], 0, read_and_reset);
    ("fan-out", [ fuse_fanout ], 0, fan);
  ]

(* The carry pass reads a body as quarter turns and frames, and everything else as it stands. *)
let check_tokens name body =
  let items = Carry_fold.list_of body in
  let tokens = Carry_fold.tokens items in
  let plain = function
    | Carry_fold.R { p; _ } | F p -> List.for_all (fun f -> f.sel = None) p
    | O _ -> true
  in
  if not (List.for_all plain tokens && Carry_fold.list_of (Carry_fold.rebuilt tokens) = items) then
    failwith
      (Printf.sprintf "selected factors: the carry pass reads a selected factor of %s as part of a gate" name)

let () =
  List.iter
    (fun (name, rules, outer, body) ->
      for k = 0 to snd (with_selected (-1) body) - 1 do
        check_tokens name (fst (with_selected k body))
      done;
      List.iter
        (fun (path, backend) ->
          let fused body = lowered rules backend body <> lowered [] backend body in
          if not (fused body) then
            failwith (Printf.sprintf "selected factors: %s: %s is not recognised" path name);
          let count = snd (with_selected (-1) body) in
          for k = outer to count - outer - 1 do
            if fused (fst (with_selected k body)) then
              failwith
                (Printf.sprintf "selected factors: %s: %s is recognised with its factor %d selected" path name
                   k)
          done;
          Printf.printf "selected factors: %s: %s, %d factors\n" path name count)
        [ ("rules", Qec_lowering.R1 "selected factors"); ("chain", Qec_lowering.Chain) ])
    gates
