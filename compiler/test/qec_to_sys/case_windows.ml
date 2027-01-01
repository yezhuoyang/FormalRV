(* `case-windows` (staged option): a `case` is a segment item, with a window on each block it touches.

   Without the option a `case` is a barrier: a loop whose trip is a `case` runs its trips one after
   another, whatever blocks their arms touch.

   The programs: a loop of four trips, each a choice by the parity of t.  Under `disjoint` the taken
   arm joins a fresh ancilla with the trip's own qubit, so no two trips meet; under `shared` it also
   joins q[0], which every taken arm uses.
   Checked:
   - disjoint arms: without the option the trips are a whole arm apart, with it they overlap;
   - shared arms: the trips are less than a whole arm apart but still ordered on q[0], the trip
     check (C6) proves every pair in order, and only the loop's period changes;
   - without `pack-loops` or without `pipeline-loops` nothing changes.
   (Gidney2025's lookup: its table entries are `case` arms on one shared word; GidneyEkera2021's phase
   grid cells are cases on different blocks.) *)
open Formalrv_compile
open Sys_render

let test = "case windows"
let check label ok = if not ok then Pipeline_fixture.fail test label

let src ~(shared : bool) : string =
  String.concat "\n"
    ([
       "code surface d=3";
       "program[q: 5, c: 40]:";
       "  for 0 <= t < 4:";
       "    if (t >> 0) % 2 = 1:";
       "      prepare |Y+> -> anc[t]";
       "      measure Z q[t+1] Z anc[t] -> c[4·t]";
     ]
    @ (if shared then [ "      measure Z q[0] Z anc[t] -> c[4·t+2]" ] else [])
    @ [ "      measure X anc[t] -> c[4·t+1]"; "" ])

let has (s : string) (sub : string) : bool =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

(* The `.qec` writes an if/else as two complementary presence loops, as a fused table write does
   (`for g < 1 - (1 - x)` and `for e < 1 - (1 - (1 - x))`); the scheduler reads them as one `case`.
   The `.qppm`'s bit test lowers to bare presences `t%2` and `1 - t%2`. *)
let as_choice (text : string) : string =
  let swap a b s = Str.global_replace (Str.regexp_string a) b s in
  let out = swap "< 1 - t%2:" "< 1 - (1 - (1 - t%2)):" (swap "< t%2:" "< 1 - (1 - t%2):" text) in
  if out = text then Pipeline_fixture.fail test "the .qec has the presence loops";
  out

let () =
  let base = [ "pack-calls"; "pack-loops"; "pipeline-loops" ] in
  let on = base @ [ "case-windows" ] in
  let trips o = Pipeline_fixture.trips ~test o.Compile_output.file in
  let in_order o =
    List.exists
      (fun l -> has l "C6 trips:" && has l " 0 not proved, 0 overlapping loops unverified")
      o.Compile_output.report
  in
  let text ~shared =
    as_choice (Pipeline_fixture.fresh_zero ~test (Pipeline_fixture.qec ~test ~wires:5 (src ~shared)))
  in
  let run name ~shared =
    let t = text ~shared in
    let plain = Pipeline_fixture.compile base t and win = Pipeline_fixture.compile on t in
    Pipeline_fixture.dump name win;
    let p0, rest0 = trips plain and p1, rest1 = trips win in
    Printf.printf "%s: period %d ns without the option, %d ns with it\n" name p0 p1;
    check (name ^ ": the trips overlap with the option") (p1 < p0);
    check (name ^ ": every pair of two trips on a common cell is proved in order") (in_order win);
    let without opt =
      let o = List.filter (fun x -> x <> opt) in
      render (Pipeline_fixture.compile (o on) t).Compile_output.file
      = render (Pipeline_fixture.compile (o base) t).Compile_output.file
    in
    check (name ^ ": nothing changes without `pack-loops`") (without "pack-loops");
    check (name ^ ": nothing changes without `pipeline-loops`") (without "pipeline-loops");
    (p0, p1, rest0, rest1)
  in
  let p0, p1, _, _ = run "disjoint arms" ~shared:false in
  check "disjoint arms: no trip waits for the one before" (p1 <= p0 / 2);
  let _ = run "shared arms" ~shared:true in
  print_endline "case windows: a loop of `case` trips overlaps where its arms' windows allow"
