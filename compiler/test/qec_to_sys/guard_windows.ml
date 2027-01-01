(* `guard-windows` (staged option): a packed guard has a window on each block it touches.

   A packed guard is one item of its segment, and the pipeliner took it as touching every block of
   its footprint from its start to its end.  Two trips whose guards meet on one block then ran a
   whole guard apart, however short the time each guard spends on that block.  With the option a
   guard has what a packed call has: for each entry of its footprint, the window in which its body
   touches it.

   The program: a loop of four trips.  Trip t measures its own qubit q[t + 1] and, when the outcome
   is 1, takes a fresh ancilla, measures it jointly with the qubits its `order` names (o: its own,
   s: q[0], which every trip shares) and measures it out.  The guards of two trips meet on q[0]
   only.  The ancilla is the `.qppm`'s |Y+>, written in the `.qec` as a fresh |0> block
   (`Pipeline_fixture.fresh_zero`): a |Y+> is a factory request, and the VM charges every
   overlapping trip its whole peak, so four trips holding one of the four factories each would be
   at least a quarter of a trip apart, whatever the windows.
   Checked:
   - one joint measurement with the shared qubit, after or before the one with its own: without
     the option the trips are a whole guard apart (115,000 ns), with it the time one guard spends
     on q[0] (24,950 ns); nothing else of the listing changes, and the trip check (C6) proves every
     pair of two trips on a common cell in order, none left unverified;
   - the shared qubit measured first and last: 139,950 ns without the option, 74,850 ns with it
     (from the first of the two measurements to the end of the second);
   - nothing changes without `pack-loops` (the guard is not packed) or without `pipeline-loops`.
   The trip check reads the ranges of the loops around the one it compares: the same four trips
   inside a loop over i, the shared qubit at q[2 - i], a truncated subtraction that is linear only
   once i <= 2 is known.  Checked: no pair is left unverified.
   (Gidney2025's power product release: a guarded CZ of 138 us holds the address qubit that every
   trip of its level shares for its last 65 us; its trips ran every 138,214 ns.) *)
open Formalrv_compile
open Sys_render

let test = "guard windows"
let check label ok = if not ok then Pipeline_fixture.fail test label

(* one trip: the measurement of q[own], and under its outcome a |Y+> ancilla measured jointly with
   the qubits [order] names and measured out; its records are c[rec ..], rec + |order| + 1 the last *)
let trip ~(indent : string) ~(own : string) ~(shared : string) ~(anc : string) ~(rec_ : int -> string)
    (order : string) : string list =
  let n = String.length order in
  [
    Printf.sprintf "%smeasure Z q[%s] -> c[%s]" indent own (rec_ 0);
    Printf.sprintf "%swhen c[%s]:" indent (rec_ 0);
    Printf.sprintf "%s  prepare |Y+> -> anc[%s]" indent anc;
  ]
  @ List.init n (fun i ->
        Printf.sprintf "%s  measure Z q[%s] Z anc[%s] -> c[%s]" indent
          (if order.[i] = 's' then shared else own)
          anc
          (rec_ (i + 1)))
  @ [ Printf.sprintf "%s  measure X anc[%s] -> c[%s]" indent anc (rec_ (n + 1)) ]

(* four trips sharing q[0] *)
let src (order : string) : string =
  let r = String.length order + 2 in
  String.concat "\n"
    ([ "code surface d=3"; Printf.sprintf "program[q: 5, c: %d]:" (4 * r); "  for 0 <= t < 4:" ]
    @ trip ~indent:"    " ~own:"t+1" ~shared:"0" ~anc:"t" ~rec_:(fun k -> Printf.sprintf "%d·t+%d" r k) order
    @ [ "" ])

(* the same four trips in each of three trips of a loop over i, sharing q[2 - i] *)
let nested : string =
  String.concat "\n"
    ([ "code surface d=3"; "program[q: 7, c: 48]:"; "  for 0 <= i < 3:"; "    for 0 <= t < 4:" ]
    @ trip ~indent:"      " ~own:"t+3" ~shared:"2-i" ~anc:"4·i+t"
        ~rec_:(fun k -> Printf.sprintf "16·i+4·t+%d" k)
        "os"
    @ [ "" ])

let has (s : string) (sub : string) : bool =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

let () =
  let base = [ "pack-calls"; "pack-loops"; "pipeline-loops" ] in
  let windows = base @ [ "guard-windows" ] in
  let trips o = Pipeline_fixture.trips ~test o.Compile_output.file in
  let in_order o =
    List.exists
      (fun l -> has l "C6 trips:" && has l " 0 not proved, 0 overlapping loops unverified")
      o.Compile_output.report
  in
  List.iter
    (fun (order, whole, held) ->
      let text = Pipeline_fixture.fresh_zero ~test (Pipeline_fixture.qec ~test ~wires:5 (src order)) in
      let plain = Pipeline_fixture.compile base text and win = Pipeline_fixture.compile windows text in
      let p0, rest0 = trips plain and p1, rest1 = trips win in
      check
        (Printf.sprintf "%s: without the option the trips are %d ns apart (found %d)" order whole p0)
        (p0 = whole);
      check (Printf.sprintf "%s: with it they are %d ns apart (found %d)" order held p1) (p1 = held);
      check (order ^ ": nothing but the loop's period changes") (rest1 = rest0);
      check (order ^ ": every pair of two trips on a common cell is proved in order") (in_order win);
      let without opt =
        let o = List.filter (fun x -> x <> opt) in
        render (Pipeline_fixture.compile (o windows) text).Compile_output.file
        = render (Pipeline_fixture.compile (o base) text).Compile_output.file
      in
      check (order ^ ": nothing changes without `pack-loops`") (without "pack-loops");
      check (order ^ ": nothing changes without `pipeline-loops`") (without "pipeline-loops"))
    [ ("os", 115000, 24950); ("so", 115000, 24950); ("sos", 139950, 74850) ];
  (* the window computation itself fails wide: an entry `c[0, 20)` written at cell 3 over 0 to 10 ns
     and read at 100 to 110 ns by an access whose signature is no entry's and whose length is
     symbolic (a parity family's read with its binder) is in use until 110 ns, not 10 *)
  let entry =
    {
      Footprints.fspace = "c";
      fbase = Gexpr.Lit 0;
      flen = Gexpr.Lit 20;
      fwrite = false;
      fopen = false;
      fguard = [];
    }
  in
  let write =
    { Dependences.space = "c"; sp = Linear_terms.span_of (Gexpr.Lit 3) (Gexpr.Lit 1); write = true }
  in
  let family =
    {
      Dependences.space = "c";
      sp = { (Linear_terms.point (Gexpr.Var "v")) with Linear_terms.len = None };
      write = false;
    }
  in
  let other = { family with Dependences.space = "syndrome" } in
  check "an access that matches no entry of its space widens the entries of its space"
    (Loop_windows.entry_windows [ entry ] 200 [ ([ write ], 0, 10); ([ family ], 100, 110) ] = [| (0, 110) |]);
  check "an access of another space does not"
    (Loop_windows.entry_windows [ entry ] 200 [ ([ write ], 0, 10); ([ other ], 100, 110) ] = [| (0, 10) |]);
  check "an entry nothing meets keeps the whole span"
    (Loop_windows.entry_windows [ entry ] 200 [] = [| (0, 200) |]);
  (* a guard's selector opens its entries with the guard and closes nothing: an entry only the
     selector meets is held for the whole guard (the VM reads the selector where the body's first
     statement starts, not at the guard's start), one the body reads again ends at that read *)
  let selector =
    { Dependences.space = "c"; sp = Linear_terms.span_of (Gexpr.Lit 3) (Gexpr.Lit 1); write = false }
  in
  let reread = ([ selector ], 100, 110) in
  check "an entry only the selector meets keeps the whole span"
    (Loop_windows.entry_windows ~opens:[ selector ] [ entry ] 200 [] = [| (0, 200) |]);
  check "an entry the body reads again opens with the guard and ends at that read"
    (Loop_windows.entry_windows ~opens:[ selector ] [ entry ] 200 [ reread ] = [| (0, 110) |]
    && Loop_windows.entry_windows [ entry ] 200 [ reread ] = [| (100, 110) |]);
  check "a selector that matches no entry opens every entry of its space"
    (Loop_windows.entry_windows ~opens:[ family ] [ entry ] 200 [ reread ] = [| (0, 110) |]
    && Loop_windows.entry_windows ~opens:[ other ] [ entry ] 200 [ reread ] = [| (100, 110) |]);
  let o =
    Pipeline_fixture.compile windows
      (Pipeline_fixture.fresh_zero ~test (Pipeline_fixture.qec ~test ~wires:7 nested))
  in
  check "inside a loop over i, the shared qubit at q[2 - i]: no pair is left unverified" (in_order o);
  print_endline
    "guard windows: two trips whose guards meet on one shared qubit ran a whole guard apart (115,000 ns); \
     with the option they are apart by the time a guard spends on that qubit (24,950 ns), nothing else \
     changes, and the trip check proves every pair in order, also inside an enclosing loop whose index the \
     shared address reads"
