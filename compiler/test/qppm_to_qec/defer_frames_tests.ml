(* `defer-frames` (Defer_frames): a loop's frame updates move to a loop of their own right after it, only when every
   later operation on their blocks commutes with them and no later trip writes what they read. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let program body =
  String.concat "\n"
    ([ "gadget cell():" ] @ List.map (( ^ ) "  ") body @ [ "program[q: 5, c: 100]:"; "  cell()"; "" ])

let code = Code.resolve ~declared:[] "surface" 3

let lowered source =
  (Qec_lowering.compile_with Qec_lowering.Chain code (Qppm_parse.parse_file source)).Rules1.file

(* a quarter rotation of Z_S X_t per trip, the lookup's write: its frames are Z on the trip's control and X on the
   shared target *)
let entry extra =
  program
    ([
       "for 0 <= S < 3:";
       "  prepare |Y+> -> anc[3·S]";
       "  measure Z q[S] X q[4] Z anc[3·S] -> m[6·S]";
       "  measure X anc[3·S] -> m[6·S+1]";
       "  when m[6·S]:";
       "    frame Z q[S] X q[4]";
       "  when m[6·S+1]:";
       "    frame Z q[S] X q[4]";
     ]
    @ extra)

let rec frames = function
  | Qec_ast.Seq (a, b) -> frames a + frames b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> frames b
  | Qec_ast.Stmt (Qec_ast.Frame _ | Qec_ast.CondFrame _) -> 1
  | _ -> 0

let rec loops = function
  | Qec_ast.Seq (a, b) -> loops a @ loops b
  | Qec_ast.ForRange _ as l -> [ l ]
  | _ -> []

(* every record band of a loop at its first trip's value: each trip writes and reads the same band *)
let one_band (p : Qec_ast.prog) : Qec_ast.prog =
  let open Qec_ast in
  let rec go v p =
    match p with
    | ForRange (w, lo, hi, b) -> ForRange (w, lo, hi, go (Some w) b)
    | Seq (a, b) -> Seq (go v a, go v b)
    | Guard (s, b) -> Guard (List.map (sel v) s, go v b)
    | Stmt (MeasLogical (f, bd)) -> Stmt (MeasLogical (f, band v bd))
    | Stmt (CondFrame (s, t)) -> Stmt (CondFrame (List.map (sel v) s, t))
    | Stmt (Decode (r, Some (c, bd))) -> Stmt (Decode (r, Some (c, band v bd)))
    | p -> p
  and band v (b : band) =
    match v with
    | None -> b
    | Some w ->
        let at e = Gexpr.fold (Gexpr.subst_idx [ (w, Gexpr.Lit 0) ] e) in
        { lo = at b.lo; hi = at b.hi }
  and sel v = function
    | SelBits (r, b, d) -> SelBits (r, band v b, d)
    | SelNot s -> SelNot (sel v s)
    | s -> s
  in
  go None p

let body (f : Qec_ast.qec_file) =
  (List.find (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = "cell") f.Qec_ast.gadgets).Qec_ast.gbody

let () =
  (* frames on X q[4] and Z q[S]: later trips touch q[4] only in X and q[S'] only in Z, so they commute *)
  let f = lowered (entry []) in
  let f', n = Defer_frames.apply f in
  check "one loop leaves its frames to a loop after it" (n = 1);
  (match loops (body f') with
  | [ main; tail ] ->
      check "the loop keeps no frame update" (frames main = 0);
      check "the loop after it holds every frame update" (frames tail = frames (body f) && frames tail > 0)
  | _ -> check "two loops" false);
  let again = Qec_text_input.parse (Qec_print.render f') in
  check "the result round-trips through the printer" (Qec_print.render again = Qec_print.render f');
  (* a Z read of the target in a later trip does not commute with its X frame *)
  let g = lowered (entry [ "  measure Z q[4] -> m[6·S+2]" ]) in
  let _, m = Defer_frames.apply g in
  check "a later Z read of the target keeps the frames in place" (m = 0);
  (* the lowering gives every trip's outcome its own band; written so that every trip writes the same band, a deferred
     frame would read the last trip's outcome *)
  let h =
    lowered (program [ "for 0 <= S < 3:"; "  measure X q[S] -> m[S]"; "  when m[S]:"; "    frame Z q[S]" ])
  in
  let _, k0 = Defer_frames.apply h in
  check "a record of its own trip: the frame moves" (k0 = 1);
  let shared =
    {
      h with
      Qec_ast.gadgets =
        List.map
          (fun (g : Qec_ast.gadget) -> { g with Qec_ast.gbody = one_band g.Qec_ast.gbody })
          h.Qec_ast.gadgets;
    }
  in
  let _, k = Defer_frames.apply shared in
  check "a record every trip writes again keeps its frame in place" (k = 0);
  (* off: the pass is not run, so nothing changes; on a loop with no frame there is nothing to move *)
  let plain = lowered (program [ "for 0 <= S < 3:"; "  measure X q[S] -> m[S]" ]) in
  let p', z = Defer_frames.apply plain in
  check "a loop without frames is left as it is" (z = 0 && Qec_print.render p' = Qec_print.render plain);
  (* a loop of frame updates alone: nothing waits for them, so nothing moves *)
  let only =
    lowered (program [ "measure X q[0] -> m[0]"; "for 0 <= S < 3:"; "  when m[0]:"; "    frame Z q[S]" ])
  in
  let _, o = Defer_frames.apply only in
  check "a loop of frame updates alone is left as it is" (o = 0);
  if !fails > 0 then exit 1;
  print_endline "defer frames: frames leave the loop only when they commute with every later trip"
