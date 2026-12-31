(* `fuse-fanout` in the pass chain (Lower_fuse.match_fan, Alloc_blocks.fan_block;
   docs/design/QPPM_TO_QEC_PASSES.md §8.5).

   A table-masked row `for j < 3: if (T[0] >> j) % 2 = 1: <ppmc's CX(q[0], q[1 + j])>`:
   - without a layout the chain fuses it into one family merge and prints R1's bytes inside
     the guard `some trip selected` (the empty arm prints `skip`);
   - under a two-family layout it fuses when the targets' family has the ancilla code, and the
     family factor names that one family;
   - it declines, and prints the bytes it prints with the pass off, when the targets' family has
     another code, and when another use of the control stands in the loop body;
   - a target axis that spans two families is refused with the pass on as with it off. *)
open Formalrv_compile
open Qec_ast

let check what b =
  if not b then (
    prerr_endline ("fuse_fanout_chain: " ^ what);
    exit 1)

let has s sub = Prog.contains_sub sub s

let cx_row ?(bit = "j") extra =
  String.concat "\n"
    ([
       "  for 0 <= j < 3:";
       "    if (T[0] >> " ^ bit ^ ") % 2 = 1:";
       "      prepare |Y+> -> anc[3·j]";
       "      measure Z q[0] X q[1+j] Z anc[3·j] -> m[6·j]";
       "      measure X anc[3·j] -> m[6·j+1]";
       "      when m[6·j]:";
       "        frame Z q[0] X q[1+j]";
       "      when m[6·j+1]:";
       "        frame Z q[0] X q[1+j]";
       "      prepare |Y+> -> anc[3·j+1]";
       "      measure Z q[0] Z anc[3·j+1] -> m[6·j+2]";
       "      measure X anc[3·j+1] -> m[6·j+3]";
       "      when m[6·j+2]:";
       "        frame Z q[0]";
       "      when m[6·j+3]:";
       "        frame Z q[0]";
       "      frame Z q[0]";
       "      prepare |Y+> -> anc[3·j+2]";
       "      measure X q[1+j] Z anc[3·j+2] -> m[6·j+4]";
       "      measure X anc[3·j+2] -> m[6·j+5]";
       "      when m[6·j+4]:";
       "        frame X q[1+j]";
       "      when m[6·j+5]:";
       "        frame X q[1+j]";
       "      frame X q[1+j]";
     ]
    @ extra)
  ^ "\n"

let text ?bit extra = "arrays  T\n\nprogram[q: 4, c: 4]:\n" ^ cx_row ?bit extra
let row = Qppm_parse.parse_file (text [])

(* the control is used once more in every trip: the body is not exactly the pattern *)
let blocked = Qppm_parse.parse_file (text [ "      frame Z q[0]" ])
let layout s = Code_layout.parse ~declared:[] s

type outcome = Printed of string * int | Refused of string

(* [fans]: the family merges of the printed program, with the family factor's family. *)
let fans (f : qec_file) : string list =
  let rec go = function
    | Stmt (MergeOp (_, Some { mfan = Some fn; _ })) -> [ fn.ffactor.lfam ]
    | Seq (a, b) -> go a @ go b
    | ForRange (_, _, _, b) | Guard (_, b) -> go b
    | _ -> []
  in
  go f.body

let last_fans = ref []

let compile ?layout ~chain ~fan source : outcome =
  Optional_passes.fuse_fanout.cell := fan;
  let run () =
    let r =
      Qec_lowering.compile_with
        (if chain then Qec_lowering.Chain else Qec_lowering.R1 "test")
        ?layout Code.steane source
    in
    match r.Rules1.refusals with
    | (name, why) :: _ -> Refused (name ^ ": " ^ why)
    | [] ->
        last_fans := fans r.file;
        Printed (Qec_print.render r.file, List.assoc "fan-out" Lower_fuse.counts |> ( ! ))
  in
  let result =
    try run () with
    | Lowering_context.Refuse1 why | Gexpr.Refused why -> Refused why
    | Code_layout.Invalid why | Qec_families.Invalid why -> Refused why
  in
  Optional_passes.fuse_fanout.cell := false;
  result

let printed what = function
  | Printed (s, n) -> (s, n)
  | Refused why ->
      prerr_endline ("fuse_fanout_chain: " ^ what ^ ": refused: " ^ why);
      exit 1

let () =
  (* the pass is the chain's: selecting it no longer selects R1 *)
  Optional_passes.fuse_fanout.cell := true;
  check "selected in the chain" (Qec_lowering.lowering_of ~layout:None = Qec_lowering.Chain);
  Optional_passes.fuse_fanout.cell := false;

  (* 1. one family *)
  let off, n_off = printed "pass off" (compile ~chain:true ~fan:false row) in
  check "pass off: no family merge" (n_off = 0 && !last_fans = []);
  let on, n_on = printed "one family" (compile ~chain:true ~fan:true row) in
  check "one family: one fused loop" (n_on = 1);
  check "one family: one family merge on the data family" (!last_fans = [ "LogicData" ]);
  check "one family: the mask is the table bit"
    (has on " * PROD j from 0 to 3 if T[0]/2^j%2 . X[LogicData[j + 1][0]]");
  let r1, _ = printed "R1" (compile ~chain:false ~fan:true row) in
  (* Guarded fan-out: the chain prints R1's bytes inside the guard
     `for 0 <= rv_g0 < 1 - (1 - T[0]%8):` (some trip selected), then the empty arm. *)
  let guard = "  for 0 <= rv_g0 < 1 - (1 - T[0]%8):"
  and other = "  for 0 <= rv_e0 < 1 - (1 - (1 - T[0]%8)):" in
  let unguard text =
    let rec go acc inside = function
      | [] -> List.rev acc
      | l :: rest when l = guard -> go acc true rest
      | l :: _ :: rest when l = other -> go acc false rest
      | l :: rest when inside && String.length l >= 4 && String.sub l 0 4 = "    " ->
          go (String.sub l 2 (String.length l - 2) :: acc) true rest
      | l :: rest -> go (l :: acc) false rest
    in
    String.concat "\n" (go [] false (String.split_on_char '\n' text))
  in
  check "one family: the chain is guarded" (has on guard && has on other);
  check "one family: inside its guard the chain prints R1's bytes" (String.equal (unguard on) r1);
  check "one family: the output differs from the unfused one" (not (String.equal on off));

  (* 2. two families: the control in one, the targets in the other, whose code is the ancilla's *)
  let two = layout "Ctl surface d=3 wires=[0,1)\nTgt steane d=3 wires=[1,4)\n" in
  let on2, n2 = printed "two families" (compile ~layout:two ~chain:true ~fan:true row) in
  check "two families: one fused loop" (n2 = 1);
  check "two families: the family merge lies in the targets' family" (!last_fans = [ "Tgt" ]);
  check "two families: the control keeps its family" (has on2 "merge Z[Ctl[0][0]] Z[LogicalAncilla[0][0]]");
  ignore (Qec_families.admit ~allow_default:false (Qec_text_input.parse on2));

  (* 3. the targets' family has another code than the ancilla: declined *)
  let other = layout "Ctl steane d=3 wires=[0,1)\nTgt surface d=3 wires=[1,4)\n" in
  let off3, _ = printed "other code, pass off" (compile ~layout:other ~chain:true ~fan:false row) in
  let on3, n3 = printed "other code" (compile ~layout:other ~chain:true ~fan:true row) in
  check "other code: declined" (n3 = 0 && !last_fans = []);
  check "other code: the output is unchanged" (String.equal on3 off3);

  (* 4. the target axis spans two families: refused alike with the pass on and off *)
  let cross = layout "A steane d=3 wires=[0,2)\nB steane d=3 wires=[2,4)\n" in
  (match
     (compile ~layout:cross ~chain:true ~fan:false row, compile ~layout:cross ~chain:true ~fan:true row)
   with
  | Refused a, Refused b ->
      check "cross-family axis: the same refusal" (String.equal a b);
      check "cross-family axis: the refusal names the boundary" (has a "crosses a family boundary")
  | _ -> check "cross-family axis: refused with the pass on and off" false);

  (* 5. another use of the control in the loop body: declined *)
  let off5, _ = printed "blocked, pass off" (compile ~chain:true ~fan:false blocked) in
  let on5, n5 = printed "blocked" (compile ~chain:true ~fan:true blocked) in
  check "intervening control use: declined" (n5 = 0 && !last_fans = []);
  check "intervening control use: the output is unchanged" (String.equal on5 off5);

  (* 6. `gadget-read`: under a layout the fan-out's own block x is read out transversally, as it is
     without a layout (Lean `fusedBlock`'s `readoutBlock`); the option changes nothing where there
     is no layout, and R1 prints the same readout *)
  let read f =
    Optional_passes.gadget_read.cell := true;
    Fun.protect ~finally:(fun () -> Optional_passes.gadget_read.cell := false) f
  in
  let surgery = "= merge Z[LogicalAncilla[0][0]] with"
  and transversal = "measure Z[LogicalAncilla[0][0]] -> " in
  let off6, _ = printed "gadget-read off" (compile ~layout:two ~chain:true ~fan:true row) in
  check "layout, option off: x is read by a one-body surgery" (has off6 surgery && not (has off6 transversal));
  let on6, n6 = printed "gadget-read" (read (fun () -> compile ~layout:two ~chain:true ~fan:true row)) in
  check "layout, option on: still one fused loop" (n6 = 1);
  check "layout, option on: x is read out transversally" (has on6 transversal && not (has on6 surgery));
  ignore (Qec_families.admit ~allow_default:false (Qec_text_input.parse on6));
  let r1_6, _ = printed "gadget-read, R1" (read (fun () -> compile ~layout:two ~chain:false ~fan:true row)) in
  check "layout, option on: R1 reads x out transversally too" (has r1_6 transversal && not (has r1_6 surgery));
  let plain_on, _ = printed "gadget-read, no layout" (read (fun () -> compile ~chain:true ~fan:true row)) in
  check "no layout: the option changes nothing" (String.equal plain_on on);
  check "no layout: x was read out transversally already" (has on transversal);

  (* 7. the row read from its high bit, `(T[0] >> 2-j) % 2` (GE2021's QROM writes `W - (j + 1)`,
     Beverland's PSSPC stage `W - 1 - j`): trip j reads bit 2 - j, so the trips read the bits
     [0, 3) and the guard is the same window `T[0] % 8`; inside it the chain prints R1's bytes *)
  let rev = Qppm_parse.parse_file (text ~bit:"2-j" []) in
  let on7, n7 = printed "reversed bits" (compile ~chain:true ~fan:true rev) in
  check "reversed bits: one fused loop" (n7 = 1 && !last_fans = [ "LogicData" ]);
  check "reversed bits: the mask is the reversed table bit"
    (has on7 " * PROD j from 0 to 3 if T[0]/2^(2 - j)%2 . X[LogicData[j + 1][0]]");
  check "reversed bits: the guard is the window of all three bits"
    (has on7 guard && has on7 "  for 0 <= rv_e0 < 1 - (1 - (1 - T[0]%8)):");
  let r1_7, _ = printed "reversed bits, R1" (compile ~chain:false ~fan:true rev) in
  check "reversed bits: inside its guard the chain prints R1's bytes" (String.equal (unguard on7) r1_7);
  (* the symbolic spellings of hi - 1 - v, and two masks that are not that bit *)
  let open Gexpr in
  let mask e = Mod (Div (Var "X", Pow (Lit 2, e)), Lit 2) in
  let window = Some (Sub (Lit 1, Sub (Lit 1, Mod (Var "X", Pow (Lit 2, Sub (Var "W", Lit 0)))))) in
  List.iter
    (fun (what, e) ->
      check ("reversed bits, symbolic: " ^ what) (Lower_fuse.fan_guard "j" (Lit 0) (Var "W") (mask e) = window))
    [
      ("W - 1 - j", Sub (Sub (Var "W", Lit 1), Var "j"));
      ("W - j - 1", Sub (Sub (Var "W", Var "j"), Lit 1));
      ("W - (j + 1)", Sub (Var "W", Add (Var "j", Lit 1)));
      ("W - (1 + j)", Sub (Var "W", Add (Lit 1, Var "j")));
    ];
  check "reversed bits: W - j (bit W at trip 0) is not the window"
    (Lower_fuse.fan_guard "j" (Lit 0) (Var "W") (mask (Sub (Var "W", Var "j"))) = None);
  check "reversed bits: another bound is not the window"
    (Lower_fuse.fan_guard "j" (Lit 0) (Var "W") (mask (Sub (Sub (Var "V", Lit 1), Var "j"))) = None);
  check "reversed bits: a mask that names the binder is not the window"
    (Lower_fuse.fan_guard "j" (Lit 0) (Var "W")
       (Mod (Div (Var "j", Pow (Lit 2, Sub (Sub (Var "W", Lit 1), Var "j"))), Lit 2))
    = None);
  print_endline
    "fuse_fanout_chain: fused in one family and under a two-family layout; three declines; gadget-read; \
     reversed bits"
