(* `root-inline` (Root_inline): the program body's calls become their gadgets' bodies.
   - the inlined program runs the same operations in the same order: every record agrees with the original's, seed by
     seed, on a toy with a plain call and a call placed by `@ shift(base)`;
   - a body binder that an argument mentions, a self call and a body naming the frame's ancillas stay calls;
   - FORMALRV_ROOT_INLINE_DEPTH levels are inlined;
   - options off, the pass is not selected. *)
open Formalrv_compile
open Qppm_ast

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let toy =
  String.concat "\n"
    [
      "params aBase, sBase, top";
      "gadget pair(x, y, r):";
      "  measure X q[x] -> c[r]";
      "  when c[r]:";
      "    frame Z q[x]";
      "  measure Z q[x] Z q[y] -> c[r+1]";
      "  when c[r+1]:";
      "    frame X q[y]";
      "  measure Z q[y] -> c[r+2]";
      "gadget two(x, r):";
      "  pair(x, x+1, r) @ id()";
      "  pair(x+1, x+2, r+3) @ id()";
      "program[q: top, c: 40]:";
      "  pair(aBase, aBase+1, 0) @ id()";
      "  pair(0, 1, 3) @ shift(sBase)";
      "  two(aBase+2, 6) @ id()";
      "  measure Z q[aBase] Z q[sBase+1] -> c[12]";
      "";
    ]

let point = [ ("aBase", 1); ("sBase", 7); ("top", 12) ]

let records file seed =
  let st = Qppm_statevector.create seed in
  Qppm_statevector.run st file point (Option.get file.prog_body);
  List.init 13 (fun i -> Hashtbl.find_opt st.Qppm_statevector.records (C, i))

let rec calls = function
  | App (a, b) -> calls a @ calls b
  | Call (n, _, _) -> [ n ]
  | Embed (_, b) -> calls b
  | _ -> []

let () =
  check "off by default" (not (Root_inline.enabled ()));
  let src = Qppm_parse.parse_file toy in
  Unix.putenv "FORMALRV_ROOT_INLINE_DEPTH" "1";
  let one, r1 = Root_inline.apply src in
  check "depth 1: the three program calls are inlined" (List.length r1.Root_inline.inlined = 3);
  check "depth 1: `two`'s own calls remain" (calls (Option.get one.prog_body) = [ "pair"; "pair" ]);
  Unix.putenv "FORMALRV_ROOT_INLINE_DEPTH" "2";
  let two, r2 = Root_inline.apply src in
  check "depth 2: no call remains"
    (calls (Option.get two.prog_body) = [] && List.length r2.Root_inline.inlined = 5);
  let agree file =
    List.for_all (fun seed -> records src seed = records file seed) (List.init 200 (fun s -> s + 1))
  in
  check "depth 1: every record agrees, seed by seed" (agree one);
  check "depth 2: every record agrees, seed by seed" (agree two);
  let varied = List.sort_uniq compare (List.init 200 (fun s -> records src (s + 1))) in
  check "control: the outcomes vary over seeds" (List.length varied > 4);
  (* a wrong placement is caught: inline the shifted call without its shift *)
  let unshift = function
    | Some b ->
        let rec go = function App (a, b) -> App (go a, go b) | Embed (_, b) -> b | p -> p in
        Some (go b)
    | None -> None
  in
  check "control: dropping the shift changes the records"
    (not (agree { two with prog_body = unshift two.prog_body }));
  Unix.putenv "FORMALRV_ROOT_INLINE_DEPTH" "1";
  let kept_src =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "params i, top";
           "gadget sweep(x):";
           "  for 0 <= i < 2:";
           "    measure Z q[x+i] -> c[x+i]";
           "gadget self(x):";
           "  self(x) @ id()";
           "gadget anc(x):";
           "  prepare |Y+> -> anc[0]";
           "program[q: top, c: 8]:";
           "  sweep(i) @ id()";
           "  sweep(2) @ id()";
           "  self(0) @ id()";
           "  anc(0) @ id()";
           "";
         ])
  in
  let _, rk = Root_inline.apply kept_src in
  check "a binder an argument mentions keeps its call; the other is inlined"
    (rk.Root_inline.inlined = [ "sweep" ] && List.mem_assoc "sweep" rk.Root_inline.kept);
  check "a self call is kept" (List.assoc_opt "self" rk.Root_inline.kept = Some "it calls itself");
  check "a body naming the frame's ancillas is kept" (List.mem_assoc "anc" rk.Root_inline.kept);
  List.iter (fun (g, why) -> Printf.printf "kept %s: %s\n" g why) rk.Root_inline.kept;
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
