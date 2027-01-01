(* `wide-loops` (staged option): the pipeliner takes a loop body of up to 1,024 items.

   The pipeliner overlaps the trips of a loop when no two of them conflict.  It compares the items
   of two trips pair by pair, so a body of more than 256 items was left as it is: one trip after
   another.  The option raises the bound to 1,024.

   The program: a loop of four trips; each trip takes a |T> state from a factory (135,000 ns) and
   measures it against [merges] data qubits of its own, one merge after another.  The trips touch
   different blocks, and the machine has four factories and decoders to spare: the VM charges the
   loop min(4, ceil(S/P)) trips, at most four, so all four may be in flight at once and the period
   is the pipeliner's least, ceil(S/512) for a body without conflicts.
   Checked:
   - with 12 merges a trip is 171 items: its trips run ceil(S/512) apart (917 ns) with the option
     and without it, and the two listings are the same;
   - with 20 merges a trip is 275 items: without the option its trips run one after another (the
     period is the trip's 668,750 ns), with it ceil(668,750/512) apart (1,307 ns), and nothing else
     of the listing changes;
   - nothing changes without `pipeline-loops`.
   (Gidney2025's power product: an AND of 496 items ran every 215,450 ns, a whole trip, where its
   trips do not conflict at half that distance.) *)
open Formalrv_compile
open Sys_render

let test = "wide loops"
let check label ok = if not ok then Pipeline_fixture.fail test label

(* four trips; trip t takes one |T> state into anc[t] and measures it against its own data qubits
   q[merges·t ..], one merge after another; its outcomes are c[(merges + 1)·t ..] *)
let src (merges : int) : string =
  let c = merges + 1 in
  String.concat "\n"
    ([
       "code surface d=3";
       Printf.sprintf "program[q: %d, c: %d]:" (4 * merges) (4 * c);
       "  for 0 <= t < 4:";
       "    prepare |T> -> anc[t]";
     ]
    @ List.init merges (fun i ->
          Printf.sprintf "    measure Z q[%d·t+%d] Z anc[t] -> c[%d·t+%d]" merges i c i)
    @ [ Printf.sprintf "    measure X anc[t] -> c[%d·t+%d]" c merges; "" ])

let qec (merges : int) : string = Pipeline_fixture.qec ~test ~wires:(4 * merges) (src merges)
let compile opts text = (Pipeline_fixture.compile opts text).Compile_output.file
let trips = Pipeline_fixture.trips ~test

let () =
  let base = [ "pack-calls"; "pack-loops"; "pipeline-loops" ] in
  (* a trip under the bound *)
  let small = qec 12 in
  let plain = compile base small and wide = compile (base @ [ "wide-loops" ]) small in
  check "12 merges: the four trips are in flight at once without the option (917 ns apart)"
    (fst (trips plain) = 917);
  check "12 merges: the option changes nothing" (render wide = render plain);
  (* a trip over it *)
  let large = qec 20 in
  let plain = compile base large and wide = compile (base @ [ "wide-loops" ]) large in
  let p0, rest0 = trips plain and p1, rest1 = trips wide in
  check "20 merges: without the option the trips run one after another (668,750 ns, a whole trip)"
    (p0 = 668750);
  check "20 merges: with it the four are in flight at once (1,307 ns apart)"
    (p1 = (668750 + 511) / 512 && p1 = 1307);
  check "20 merges: nothing but the loop's period changes" (rest1 = rest0);
  check "nothing changes without `pipeline-loops`"
    (render (compile [ "pack-calls"; "pack-loops"; "wide-loops" ] large)
    = render (compile [ "pack-calls"; "pack-loops" ] large));
  print_endline
    "wide loops: a loop whose trip is 275 items ran one trip after another; with the option its four trips \
     are in flight at once, as those of a trip of 171 items are without it; nothing else changes"
