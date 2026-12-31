(* The printer of a `.sysprog` body: a long sequence, and nested loops, guards and calls. *)
open Formalrv_compile
open Sys_ast
open Sys_lines
open Gexpr

let () =
  let leaf = Op (mk (Gate1q "H") ~at:(Lit 40) ~sites:[ site_at RData (Lit 0) ]) in
  let left = List.init 100000 (fun _ -> leaf) |> seq_all in
  let printed = prog_lines 1 left in
  assert (List.length printed = 100000);
  assert (List.for_all (( = ) "  @40 ns  H  data[0]") printed);
  let nested =
    Seq
      ( ForRange ("i", Lit 0, Lit 2, Lit 40, Guard ([ { rreg = CSyn; rbase = Lit 0; rlen = Lit 1 } ], Skip)),
        Call ("pulse", [ Lit 3 ], Lit 80) )
  in
  assert (
    prog_lines 1 nested
    = [ "  for 0 <= i < 2 every 40 ns:"; "    when syndrome[0]:"; "      skip"; "  @80 ns  call pulse(3)" ]);
  print_endline "sysprog printing: PASS"
