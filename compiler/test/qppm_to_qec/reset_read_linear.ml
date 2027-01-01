(* `reset-read-linear`: R1's `reset-read` tells records apart by a nonzero constant difference of
   their indices, as its CX fusions do.

   The gadget is the loop of GE2021's unlookup phase-up as the canonical `.qppm` writes it (finding
   J9): per trip, ppmc's H on q[i] (three |Y+> quarter rotations whose records are `m[6·i]` to
   `m[6·i + 5]`), a Z readout into `c[i]` and its flip.  The quarter rotations' records differ by
   literals only after their indices are expanded, so without the option R1 cannot show them
   distinct and keeps the H; with it the trip is the transversal X read of q[i] and its reset.  A
   loop whose records repeat (`m[0]` in every quarter) is not told apart either way. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL reset read linear: %s\n" label;
    exit 1)

let quarter (axis : string) (a : string) (m0 : string) (m1 : string) : string list =
  [
    Printf.sprintf "    prepare |Y+> -> anc[%s]" a;
    Printf.sprintf "    measure %s q[i] Z anc[%s] -> m[%s]" axis a m0;
    Printf.sprintf "    measure X anc[%s] -> m[%s]" a m1;
    Printf.sprintf "    when m[%s]:" m0;
    Printf.sprintf "      frame %s q[i]" axis;
    Printf.sprintf "    when m[%s]:" m1;
    Printf.sprintf "      frame %s q[i]" axis;
  ]

(* the loop, its quarter rotations' records at [r k] *)
let source (r : int -> string) : string =
  String.concat "\n"
    ([ "code surface d=3"; "gadget g(n):"; "  for 0 <= i < n:" ]
    @ quarter "Z" "3·i" (r 0) (r 1)
    @ quarter "X" "3·i+1" (r 2) (r 3)
    @ quarter "Z" "3·i+2" (r 4) (r 5)
    @ [
        "    measure Z q[i] -> c[i]";
        "    when c[i]:";
        "      frame X q[i]";
        "program[q: 4, c: 4]:";
        "  g(4)";
        "";
      ])

(* the number of applications R1 records, with the two options as given *)
let applications ~(linear : bool) (text : string) : int =
  Optional_passes.reset_read.cell := true;
  Optional_passes.reset_read_linear.cell := linear;
  Fun.protect ~finally:(fun () ->
      Optional_passes.reset_read.cell := false;
      Optional_passes.reset_read_linear.cell := false)
  @@ fun () ->
  Measurement_lowering.reset_read_count := 0;
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let r = Qec_lowering.compile_with (Qec_lowering.R1 "test") surface (Qppm_parse.parse_file text) in
  check "the source lowers" (r.Rules1.refusals = []);
  !Measurement_lowering.reset_read_count

let () =
  let trip k = Printf.sprintf "6·i+%d" k in
  let canonical = source (fun k -> if k = 0 then "6·i" else trip k) in
  check "without the option R1 keeps the H of the canonical records" (applications ~linear:false canonical = 0);
  check "with it the trip is an X read and a reset" (applications ~linear:true canonical = 1);
  let repeated = source (fun k -> if k mod 2 = 0 then "6·i" else "6·i+1") in
  check "records that repeat are not told apart, with the option or without"
    (applications ~linear:true repeated = 0 && applications ~linear:false repeated = 0);
  print_endline
    "reset read linear: the canonical records m[6i+k] are told apart with the option and not without; \
     repeated records never"
