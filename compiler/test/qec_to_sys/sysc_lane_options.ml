(* The staged scheduler's lane options (`closed-spans`, `unit-share=N`, `share-roots=`,
   `split-hulls`), docs/design/QEC_TO_SYS_PASSES.md.

   `Sysc_ir.closed_value` reads a span the way `pack`, `independent-trips` and C6 do under
   `closed-spans`: a literal always; a closed expression (bounded sums with closed bounds, reads
   and maxima of the compiler's own listing tables) only with the option on; never an expression
   with a free variable or a table the compiler did not register.  The values are checked
   against direct arithmetic.  Controls: with the option off only literals have a value; a free
   variable, an unknown table and a read past a table's end have none. *)
open Formalrv_compile
open Gexpr

let fails = ref 0

let check name ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" name)

let () =
  Hashtbl.reset Sys_ast.listing_tables;
  Hashtbl.replace Sys_ast.listing_tables "rvCatLayers" [| 0; 1; 2; 2; 3; 3; 3; 3; 4 |];
  Hashtbl.replace Sys_ast.listing_tables "rvPow2" [| 1; 2; 4; 8; 16 |];
  (* the shape of a lane core's span: 33*(Σ t < 64 . 40) + 1728*((tablemax(rvPow2, L[4]) - 1)*L[4])
     + 259200*L[4] + 99030128 *)
  let l4 = Arr ("rvCatLayers", Lit 4) in
  let span =
    Add
      ( Add
          ( Add
              ( Mul (Lit 33, Sum ("t", Lit 64, Lit 40)),
                Mul (Lit 1728, Mul (Sub (TableMax ("rvPow2", Add (Sub (l4, Lit 1), Lit 1)), Lit 1), l4)) ),
            Mul (Lit 259200, l4) ),
        Lit 99030128 )
  in
  let expected = (33 * (64 * 40)) + (1728 * ((4 - 1) * 3)) + (259200 * 3) + 99030128 in
  (* tablemax(rvPow2, 3) = 4 *)
  Sysc_ir.closed_spans := false;
  check "off: literal" (Sysc_ir.closed_value (Lit 7) = Some 7);
  check "off: closed expression has no value" (Sysc_ir.closed_value span = None);
  Sysc_ir.closed_spans := true;
  check "on: literal" (Sysc_ir.closed_value (Lit 7) = Some 7);
  check "on: the lane core's span" (Sysc_ir.closed_value span = Some expected);
  check "on: a sum whose body reads its binder"
    (Sysc_ir.closed_value (Sum ("k", Lit 4, Mul (Var "k", Lit 3))) = Some 18);
  (* controls *)
  check "on: free variable" (Sysc_ir.closed_value (Add (span, Var "P")) = None);
  check "on: unknown table" (Sysc_ir.closed_value (Arr ("Tanf", Lit 0)) = None);
  check "on: read past the table" (Sysc_ir.closed_value (Arr ("rvPow2", Lit 5)) = None);
  check "on: sum with a free bound" (Sysc_ir.closed_value (Sum ("k", Var "n", Lit 1)) = None);
  Sysc_ir.closed_spans := false

(* A lane's loop-3 records, read by its `gUnloop3` cb-relatively as `Y + (A - Y)` (A the third
   loop's band, Y the lane's record base), are exact under gRestL's carried precondition
   `cb + 16*PR <= RB3 + W1*L1W` and the pipeliner's trip bound `w <= 14`, when RB3 is written without
   a truncated subtraction: the precondition's forms are taken before the facts hold, so a
   `(P/16 - 1)` in both would be an opaque atom in the fact and a linear form in the address. *)
let () =
  let p = Var "P" and q = Div (Var "P", Lit 16) and w = Var "rv_pipetrip" in
  let cb = Var "qecParam104" and rb = Var "recBase" in
  let rb3 pad = Add (Add (rb, Lit 987712), Mul (Add (p, pad), Lit 84876)) in
  let a pad = Add (rb3 pad, Mul (Lit 37, Add (Var "t", Mul (w, q)))) in
  let y = Add (Lit 22236, Add (cb, Mul (Lit 84876, w))) in
  let exact_with pad =
    let fact =
      Linear_facts.fsub
        (Linear_bounds.form_of (Add (rb3 pad, Lit 61732)))
        (Linear_bounds.form_of (Add (cb, Lit 1358016)))
    in
    let bound = Linear_facts.fsub ([], 14) (Linear_bounds.form_of w) in
    let p16 = Linear_facts.fsub (Linear_bounds.form_of p) ([], 16) in
    Linear_bounds.with_facts ~ge:[ fact; bound; p16 ] (fun () ->
        let t, _ = Exact_forms.exact (Sub (a pad, y)) in
        not (List.exists (fun (n, _) -> String.contains n '-') t))
  in
  let monus = Mul (Sub (q, Lit 1), Lit 15) and plain = Mul (q, Lit 15) in
  check "RB3 without a truncated subtraction: the cb-relative read is exact" (exact_with plain);
  check "control: RB3 with (P/16 - 1): the read stays an opaque atom" (not (exact_with monus))

(* `split-hulls`: gLoop2Step's last data entry, base `S + 3*((n - 1) - (n - 2)) + 4` and length
   `e - base` with `e = S + 3*(n - 1) + 5`, hulled over its 12 trips n in [21, 33).  Every trip
   writes [S + 7, e): the hull is [S + 4, S + 98) with the option, 94 wide, and 130 wide without
   (the base's high 40 plus e's high 98 less the base's low 4).  Each trip's accesses lie in the
   hull.  Controls: a length `e - c` whose `c` is not the base, and a literal length, are hulled
   the same either way. *)
(* `unit-share=N`: a shared unit's private-ancilla budget is 1/N of the room; an unshared unit and
   the option off keep the room *)
let () =
  let open Formalrv_compile in
  Service_load.unit_share := 1;
  Service_load.share_units := None;
  check "unit-share off: the room" (Service_load.share_budget "lane" (Some 1600) = Some 1600);
  Service_load.unit_share := 16;
  check "unit-share=16, no roots: every unit gets 1/16"
    (Service_load.share_budget "lane" (Some 1600) = Some 100);
  let t = Hashtbl.create 4 in
  Hashtbl.replace t "lane" ();
  Service_load.share_units := Some t;
  check "unit-share=16, a root: 1/16" (Service_load.share_budget "lane" (Some 1600) = Some 100);
  check "unit-share=16, not a root: the room" (Service_load.share_budget "parent" (Some 1600) = Some 1600);
  check "no budget stays none" (Service_load.share_budget "lane" None = None);
  Service_load.unit_share := 1;
  Service_load.share_units := None

let () =
  let n = Var "n" and x = Var "S" in
  let b = Add (Add (x, Mul (Lit 3, Sub (Sub (n, Lit 1), Sub (n, Lit 2)))), Lit 4) in
  let e = Add (Add (x, Mul (Lit 3, Sub (n, Lit 1))), Lit 5) in
  let entry len =
    { Footprints.fspace = "data"; fbase = b; flen = len; fwrite = true; fopen = false; fguard = [] }
  in
  let hull f =
    match Footprints.hull_over "n" (Lit 21) (Lit 33) f with
    | Some h -> (
        match (Linear_terms.split h.Footprints.fbase, fold h.Footprints.flen) with
        | ("1*S", lo), Lit w -> Some (lo, w)
        | _ -> None)
    | None -> None
  in
  let both f =
    Footprints.split_hulls := false;
    let off = hull f in
    Footprints.split_hulls := true;
    let on = hull f in
    Footprints.split_hulls := false;
    (off, on)
  in
  let off, on = both (entry (Sub (e, b))) in
  check "split-hulls off: 130 wide" (off = Some (4, 130));
  check "split-hulls on: [S + 4, S + 98)" (on = Some (4, 94));
  (match on with
  | Some (lo, w) ->
      for k = 21 to 32 do
        let bk = (3 * max 0 (k - 1 - (k - 2))) + 4 and ek = (3 * (k - 1)) + 5 in
        check (Printf.sprintf "split-hulls on: trip n = %d inside" k) (lo <= bk && ek <= lo + w)
      done
  | None -> ());
  let c = Add (x, Lit 4) in
  let off, on = both (entry (Sub (e, c))) in
  check "split-hulls control: a length less another base" (off = on && on <> None);
  let off, on = both (entry (Lit 729)) in
  check "split-hulls control: a literal length" (off = on && on <> None);
  if !fails = 0 then
    print_endline
      "sysc_lane_options: closed spans evaluated exactly, loop hulls split, lane record reads exact, shared \
       units hold 1/N of the room; 8 controls hold"
  else exit 1
