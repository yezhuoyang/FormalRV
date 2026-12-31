(* `read-frames` (.qppm -> .qppm, optional): an X readout whose correction is a lone frame, or that has none,
   takes the destructive form.

   With the option the verified chain's `Lower_fuse.match_reset` also reads `when r: frame X q` alone, as R1 does
   (`mxDescending`, the release of a used lookup output); that guard desugars to a guarded frame, which the rule
   read only with `reset-read-transported`.  And a readout with no correction at all is rewritten:

     H q; M(Z_q) -> r
       becomes
     H q; M(Z_q) -> r; when r: frame X q; when r: frame X q

   The two frames cancel, so this is the same program.  The first pair is what `reset-read` asks for
   (`Measurement_lowering.match_reset_read`, `Lower_fuse.match_reset`), so the three quarter rotations and the Z merge become a
   transversal X read and a reset, and the second frame gives the wire the read value back in software.  This is
   the readout of a register known elsewhere, as Gidney 2025 prices it (G25 F25: the Fourier readout's H, every
   readout without its own correction).  A window that already opens a guard on its record is left alone: that
   is the form the rule already reads.  Test: compiler/test/qppm_to_qec/carry_fold_tests.ml. *)
open Qppm_ast

let enabled () = !(Optional_passes.read_frames.cell)
let rec list_of = function App (a, b) -> list_of a @ list_of b | Nop -> [] | x -> [ x ]
let same_site a b = a.creg = b.creg && Cnot_conj.same a.cidx b.cidx
let count = ref 0

(* The 16 items at the head of [items], when they are H q; M(Z_q) -> r and no guard on r comes next. *)
let window (items : ast list) =
  match Toggle_fold.split_at 16 items with
  | Some (read, rest) -> (
      match
        Measurement_lowering.match_reset_read
          (read
          @ [
              (match List.nth read 15 with
              | MeasP ([ z ], r) -> Cond (r, FrameP [ { z with kind = X } ])
              | Meas (q, dst) ->
                  Cond ({ creg = C; cidx = dst }, FrameP [ { qubit = q; kind = X; reg = Q; sel = None } ])
              | _ -> Nop);
            ])
      with
      | Some (q, r, _, _) ->
          let guarded =
            match rest with Cond (s, _) :: _ | CondNot (s, _) :: _ -> same_site s r | _ -> false
          in
          if guarded then None else Some (read, { q with kind = X; sel = None }, r, rest)
      | None -> None)
  | None -> None

let rec rewrite (p : ast) : ast = seq_all (block (list_of p))

and block (items : ast list) : ast list =
  match window items with
  | Some (read, x, r, rest) ->
      incr count;
      read @ [ Cond (r, FrameP [ x ]); Cond (r, FrameP [ x ]) ] @ block rest
  | None -> ( match items with [] -> [] | x :: rest -> inner x :: block rest)

and inner = function
  | ForRange (v, a, b, p) -> ForRange (v, a, b, rewrite p)
  | ForRangeH (v, a, b, p) -> ForRangeH (v, a, b, rewrite p)
  | ForRangeDown (v, a, p) -> ForRangeDown (v, a, rewrite p)
  | Ite (g, a, b) -> Ite (g, rewrite a, rewrite b)
  | Cond (s, p) -> Cond (s, rewrite p)
  | CondNot (s, p) -> CondNot (s, rewrite p)
  | Embed (e, p) -> Embed (e, rewrite p)
  | x -> x

(* The program with every such readout rewritten, and how many there were. *)
let apply (f : qppm_file) : qppm_file * int =
  count := 0;
  let gadgets = List.map (fun (g : gadget) -> { g with gbody = rewrite g.gbody }) f.gadgets in
  let prog_body = Option.map rewrite f.prog_body in
  ({ f with gadgets; prog_body }, !count)
