(* The runtime of a `.prog` stage: how a stage is cut into units changes nothing but the cost of finding its path. *)

open Formalrv_compile
open Runtime_checks

(* The cut changes nothing at the program layer: a Toffoli of a timed macro takes
   10, nothing else takes time *)
let () =
  let services = Runtime_spec.parse_services "services s\ntick 1 ns\nservice tof 10 ns\n" in
  let walk macros lines =
    (Layer_runtime.prog ~lp:(Unit_forms.create `Generate) ~services
       ~macros:(List.map (fun m -> (m, "tof")) macros)
       ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[]
       (Prog.parse_file (String.concat "\n" (("map id()(i) = i" :: "" :: lines) @ [ "" ]))))
      .ticks
  in
  let same name expected results =
    check
      (Printf.sprintf "%s: %d in every cut (got %s)" name expected
         (String.concat ", " (List.map string_of_int results)))
      (List.for_all (( = ) expected) results)
  in
  let t = [ "gadget t[q: 6](a):"; "  CCX(a, a+1, a+2)"; "" ] in
  let w = [ "gadget w[q: 6, c: cb+1](cb):"; "  measure (2) ↦ c[cb]"; "" ] in
  let program lines = "program p[q: 6, c: 100]:" :: List.map (fun l -> "  " ^ l) lines in
  (* A record measured in a gadget through its formal, after a Toffoli on its qubit (10),
     and read by the caller before a second Toffoli (20). *)
  let reader = [ "when c[5]:"; "  X(3)"; "t(3) @ id()" ] in
  same "prog: a record measured through a formal and read by the caller" 20
    [
      walk [ "t" ] (t @ program ("t(0) @ id()" :: "measure (2) ↦ c[5]" :: reader));
      walk [ "t" ] (t @ w @ program ("t(0) @ id()" :: "w(5) @ id()" :: reader));
      walk [ "t" ]
        (t @ w
        @ [ "gadget mid[q: 6, c: b+3](b):"; "  t(0) @ id()"; "  w(b+2) @ id()"; "" ]
        @ program ("mid(3) @ id()" :: reader));
    ];
  (* A timed macro called under a guard waits for the guard's record: one unit of both
     Toffolis and the guard, and the second Toffoli a unit under the guard. *)
  same "prog: a call under a guard" 20
    [
      walk [ "all" ]
        ([
           "gadget all[q: 6, c: 6]():";
           "  CCX(0, 1, 2)";
           "  measure (2) ↦ c[5]";
           "  when c[5]:";
           "    CCX(3, 4, 5)";
           "";
         ]
        @ program [ "all() @ id()" ]);
      walk [ "t" ] (t @ program [ "t(0) @ id()"; "measure (2) ↦ c[5]"; "when c[5]:"; "  t(3) @ id()" ]);
    ]

(* `walk wide-parities` at the program layer: a parity guard over more than
   [wide_parity] records reads every program record (Program_all) instead of each. A
   Toffoli of a timed macro takes 10. Wide against the records read one by one (the exact
   longest path) where the parity reads every record stored, looped against written out. *)
let () =
  let services = Runtime_spec.parse_services "services s\ntick 1 ns\nservice tof 10 ns\n" in
  let parse lines = Prog.parse_file (String.concat "\n" (("map id()(i) = i" :: "" :: lines) @ [ "" ])) in
  let run ?wide_parity ?(decompose = []) macros lines =
    let lp = Unit_forms.create `Generate in
    let r =
      Layer_runtime.prog ~lp ?wide_parity ~decompose ~services
        ~macros:(List.map (fun m -> (m, "tof")) macros)
        ~point:[]
        ~arrays:(fun _ _ -> None)
        ~unknown_tables:[] (parse lines)
    in
    (lp, r)
  in
  let walk ?wide_parity ?decompose macros lines = (snd (run ?wide_parity ?decompose macros lines)).ticks in
  let wide ?decompose macros lines = walk ~wide_parity:2 ?decompose macros lines in
  let same name expected results =
    check
      (Printf.sprintf "prog wide: %s: %d in every walk (got %s)" name expected
         (String.concat ", " (List.map string_of_int results)))
      (List.for_all (( = ) expected) results)
  in
  let program lines = "program p[q: 9, c: 1000]:" :: List.map (fun l -> "  " ^ l) lines in
  let gadget head body = (head :: List.map (fun l -> "  " ^ l) body) @ [ "" ] in
  let tof k a = List.init k (fun _ -> Printf.sprintf "CCX(%d, %d, %d)" a (a + 1) (a + 2)) in
  (* s: a store after a Toffoli on 0..2; p n: a parity over n cells guarding a Toffoli
     on 6..8 (a parity guard holds no call at this layer) *)
  let parity n = Printf.sprintf "when ⊕ k < %d . (c[k*3 + 7] ∧ 1 != 0):" n in
  let g_s = gadget "gadget s[q: 9, c: 1000](cb):" (tof 1 0 @ [ "measure (2) ↦ c[cb]" ]) in
  let g_p n = gadget "gadget p[q: 9, c: 1000]():" (parity n :: List.map (fun l -> "  " ^ l) (tof 1 6)) in
  let par = [ "p() @ id()" ] in
  let looped ?(g = []) n head tail =
    g @ g_s @ program (head @ [ Printf.sprintf "for 0 <= i < %d:" n; "  s(i*3 + 7) @ id()" ] @ tail)
  in
  let unrolled ?(g = []) n head tail =
    g @ g_s @ program (head @ List.init n (fun i -> Printf.sprintf "s(%d) @ id()" ((i * 3) + 7)) @ tail)
  in
  let four ?g ?(m = [ "p"; "s" ]) name n head tail =
    let exact = walk m (unrolled ?g n head tail) in
    same name exact
      [ wide m (unrolled ?g n head tail); wide m (looped ?g n head tail); walk m (looped ?g n head tail) ];
    exact
  in
  (* T2/T9b: n trips, each store on the chain of the last, then a parity over every cell *)
  List.iter
    (fun n ->
      let e = four ~g:(g_p n) (Printf.sprintf "T2 %d stores then a parity over all of them" n) n [] par in
      check (Printf.sprintf "prog wide: T2 the parity waits for the last store: %d" e) (e = (10 * n) + 10))
    [ 4; 40; 200 ];
  (* T5: a guarded parity before the loop, delayed by a guard on a cell stored late (50):
     every store of the loop waits for the parity's read (write after read) *)
  let late = [ "h() @ id()"; "when c[2]:"; "  p() @ id()" ] in
  let g_h = gadget "gadget h[q: 9, c: 1000]():" (tof 5 3 @ [ "measure (5) ↦ c[2]" ]) in
  List.iter
    (fun n ->
      let e =
        four
          ~g:(g_h @ g_p 4)
          ~m:[ "h"; "p"; "s" ]
          (Printf.sprintf "T5 a guarded parity before a %d-trip loop" n)
          n late []
      in
      check
        (Printf.sprintf "prog wide: T5 the stores wait for the parity's read at 50: %d" e)
        (e = 50 + (10 * n)))
    [ 4; 24 ];
  (* T3: a store and a parity in one unit, every trip; the parity of trip i reads its
     own unit's store (at 10i), so the last body ends at 10n+10 *)
  let g_s3 =
    gadget "gadget s[q: 9, c: 1000](cb):"
      (tof 1 0 @ [ "measure (2) ↦ c[cb]"; parity 4 ] @ List.map (fun l -> "  " ^ l) (tof 1 6))
  in
  let t3 f n = g_s3 @ program (f n) in
  let lp3 n = [ Printf.sprintf "for 0 <= i < %d:" n; "  s(i*3 + 7) @ id()" ]
  and up3 n = List.init n (fun i -> Printf.sprintf "s(%d) @ id()" ((i * 3) + 7)) in
  List.iter
    (fun n ->
      let exact = walk [ "s" ] (t3 up3 n) in
      same
        (Printf.sprintf "T3 %d trips, a store and a parity in each" n)
        exact
        [ wide [ "s" ] (t3 up3 n); wide [ "s" ] (t3 lp3 n); walk [ "s" ] (t3 lp3 n) ];
      check
        (Printf.sprintf "prog wide: T3 the last parity waits for its own unit's store: %d" exact)
        (exact = (10 * n) + 10))
    [ 4; 16; 40 ];
  refuses "prog wide: a store after a wide parity in one unit" (fun () ->
      wide [ "r" ]
        (gadget "gadget r[q: 9, c: 1000]():"
           ([ parity 4 ] @ List.map (fun l -> "  " ^ l) (tof 1 6) @ [ "measure (2) ↦ c[7]" ])
        @ program [ "r() @ id()" ]));
  (* T11: the unit memo. p (a parity unit) is applied twice at the same relative wires,
     before and after a late store on a chain of its own (200) *)
  let g_w = gadget "gadget w[q: 9]():" (tof 5 6) in
  let g_s20 = gadget "gadget s[q: 9, c: 1000](cb):" (tof 20 0 @ [ "measure (2) ↦ c[cb]" ]) in
  let gs = g_w @ g_p 4 @ g_s20 in
  let t11 = gs @ program [ "w() @ id()"; "p() @ id()"; "s(7) @ id()"; "p() @ id()" ] in
  let e = walk [ "p"; "s"; "w" ] t11 in
  check (Printf.sprintf "prog wide: T11 the second parity waits for the store: 210 (got %d)" e) (e = 210);
  same "T11 a parity unit applied before and after a store" e [ wide [ "p"; "s"; "w" ] t11 ];
  (* T13: the shared-call memo: mid (walked) calls p; visited before and after the store *)
  let gm = gs @ gadget "gadget mid[q: 9, c: 1000]():" [ "p() @ id()" ] in
  let t13 = gm @ program [ "w() @ id()"; "mid() @ id()"; "mid() @ id()"; "s(7) @ id()"; "mid() @ id()" ] in
  let e = walk ~decompose:[ "mid" ] [ "p"; "s"; "w" ] t13 in
  check (Printf.sprintf "prog wide: T13 the last parity waits for the store: 210 (got %d)" e) (e = 210);
  same "T13 a walked call of a parity visited before and after a store" e
    [
      wide ~decompose:[ "mid" ] [ "p"; "s"; "w" ] t13; walk [ "p"; "s"; "w" ] t13; wide [ "p"; "s"; "w" ] t13;
    ];
  (* T13b: visits past the longest unit, long after the last parity read; the store comes
     late (1010) on a chain of its own *)
  let gm2 =
    gm
    @ gadget "gadget u[q: 9]():" (tof 20 0)
    @ gadget "gadget s1[q: 9, c: 1000](cb):" (tof 1 0 @ [ "measure (2) ↦ c[cb]" ])
  in
  let ws = List.init 6 (fun _ -> "w() @ id()") and us = List.init 5 (fun _ -> "u() @ id()") in
  let t13b =
    gm2
    @ program
        (us @ ws @ [ "mid() @ id()" ] @ ws @ [ "mid() @ id()" ] @ ws @ [ "s1(7) @ id()"; "mid() @ id()" ])
  in
  let m = [ "p"; "s1"; "u"; "w" ] in
  let e = walk ~decompose:[ "mid" ] m t13b in
  check (Printf.sprintf "prog wide: T13b the last parity waits for the late store: 1020 (got %d)" e) (e = 1020);
  same "T13b a walked call visited past the longest unit, before and after a store" e
    [ wide ~decompose:[ "mid" ] m t13b; walk m t13b; wide m t13b ];
  (* Stages with no wide parity: the ticks and every certificate *)
  let digest ?wide_parity ?decompose macros lines =
    let lp, r = run ?wide_parity ?decompose macros lines in
    let certs = List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) lp.certificates []) in
    Printf.sprintf "%d/%d/%s" r.ticks (List.length certs)
      (Digest.to_hex (Digest.string (Marshal.to_string certs [])))
  in
  List.iteri
    (fun i (decompose, macros, lines) ->
      Printf.printf "PROGD %d %s\n%!" i (try digest ~decompose macros lines with e -> Printexc.to_string e))
    [
      ([], [ "p"; "s" ], unrolled ~g:(g_p 40) 40 [] par);
      ([], [ "p"; "s" ], looped ~g:(g_p 40) 40 [] par);
      ([], [ "h"; "p"; "s" ], looped ~g:(g_h @ g_p 4) 24 late []);
      ([], [ "s" ], t3 lp3 16);
      ([], [ "p"; "s"; "w" ], t11);
      ([ "mid" ], [ "p"; "s"; "w" ], t13);
      ([ "mid" ], m, t13b);
    ]

(* Review cases, round 5: the prog layer *)
let () =
  let services = Runtime_spec.parse_services "services s\ntick 1 ns\nservice tof 10 ns\n" in
  let parse lines = Prog.parse_file (String.concat "\n" (("map id()(i) = i" :: "" :: lines) @ [ "" ])) in
  let r5_run ?(decompose = []) macros lines =
    let lp = Unit_forms.create `Generate in
    let r =
      Layer_runtime.prog ~lp ~decompose ~services
        ~macros:(List.map (fun m -> (m, "tof")) macros)
        ~point:[]
        ~arrays:(fun _ _ -> None)
        ~unknown_tables:[] (parse lines)
    in
    (lp, r)
  in
  let program ?(c = "1000") lines =
    Printf.sprintf "program p[q: 9, c: %s]:" c :: List.map (fun l -> "  " ^ l) lines
  in
  let gadget head body = (head :: List.map (fun l -> "  " ^ l) body) @ [ "" ] in
  let tof k a = List.init k (fun _ -> Printf.sprintf "CCX(%d, %d, %d)" a (a + 1) (a + 2)) in
  let parity n = Printf.sprintf "when ⊕ k < %d . (c[k*3 + 7] ∧ 1 != 0):" n in
  let ind l = List.map (fun x -> "  " ^ x) l in
  let g_s = gadget "gadget s[q: 9, c: 1000](cb):" (tof 1 0 @ [ "measure (2) ↦ c[cb]" ]) in
  let g_s20 = gadget "gadget s[q: 9, c: 1000](cb):" (tof 20 0 @ [ "measure (2) ↦ c[cb]" ]) in
  let g_w = gadget "gadget w[q: 9]():" (tof 5 6) in
  let g_pm n = gadget "gadget pm[q: 9, c: 1000]():" (parity n :: ind [ "measure (6) ↦ c[500]" ]) in
  let g_r = gadget "gadget r[q: 9, c: 1000]():" [ "when c[500]:"; "  CCX(3, 4, 5)" ] in
  let g_pn n = gadget "gadget pn[q: 9, c: 1000]():" (parity n :: ind ("when c[2]:" :: ind (tof 1 6))) in
  let g_np n = gadget "gadget np[q: 9, c: 1000]():" ("when c[2]:" :: ind (parity n :: ind (tof 1 6))) in
  let g_h = gadget "gadget h[q: 9, c: 1000]():" (tof 5 3 @ [ "measure (5) ↦ c[2]" ]) in
  let g_p n = gadget "gadget p[q: 9, c: 1000]():" (parity n :: ind (tof 1 6)) in
  let big = "4611686018427387899" in
  let g_x =
    gadget "gadget x[q: 9, c: 4611686018427387900]():" (tof 3 0 @ [ "measure (2) ↦ c[" ^ big ^ "]" ])
  in
  let g_y = gadget "gadget y[q: 9, c: 4611686018427387900]():" [ "when c[" ^ big ^ "]:"; "  CCX(6, 7, 8)" ] in
  let g_z = gadget "gadget z[q: 9, c: 4611686018427387900]():" (tof 1 3 @ [ "measure (5) ↦ c[9]" ]) in
  let cases =
    [
      (* 0..2: a measurement under a parity guard, read later *)
      ( "A pm then r",
        [],
        [ "pm"; "r"; "s" ],
        g_s @ g_pm 4 @ g_r
        @ program
            (List.init 4 (fun i -> Printf.sprintf "s(%d) @ id()" ((i * 3) + 7))
            @ [ "pm() @ id()"; "r() @ id()" ]) );
      ( "A pm then r, looped",
        [],
        [ "pm"; "r"; "s" ],
        g_s @ g_pm 4 @ g_r @ program [ "for 0 <= i < 4:"; "  s(i*3 + 7) @ id()"; "pm() @ id()"; "r() @ id()" ]
      );
      (* nested guards *)
      ( "N parity { record }",
        [],
        [ "h"; "pn"; "s" ],
        g_s @ g_h @ g_pn 4
        @ program
            (("h() @ id()" :: List.init 4 (fun i -> Printf.sprintf "s(%d) @ id()" ((i * 3) + 7)))
            @ [ "pn() @ id()" ]) );
      ( "N record { parity }",
        [],
        [ "h"; "np"; "s" ],
        g_s @ g_h @ g_np 4
        @ program
            (("h() @ id()" :: List.init 4 (fun i -> Printf.sprintf "s(%d) @ id()" ((i * 3) + 7)))
            @ [ "np() @ id()" ]) );
      ( "N record { parity }, looped",
        [],
        [ "h"; "np"; "s" ],
        g_s @ g_h @ g_np 4 @ program [ "h() @ id()"; "for 0 <= i < 4:"; "  s(i*3 + 7) @ id()"; "np() @ id()" ]
      );
      (* a store and a parity in two units of one trip of a relocated loop *)
      ( "T12 4",
        [],
        [ "p"; "s"; "w" ],
        g_w @ g_p 4 @ g_s20
        @ program
            ("w() @ id()"
            :: List.concat
                 (List.init 4 (fun i -> [ Printf.sprintf "s(%d) @ id()" ((i * 3) + 7); "p() @ id()" ]))) );
      ( "T12 4 looped",
        [],
        [ "p"; "s"; "w" ],
        g_w @ g_p 4 @ g_s20
        @ program [ "w() @ id()"; "for 0 <= i < 4:"; "  s(i*3 + 7) @ id()"; "  p() @ id()" ] );
      ( "T12 30",
        [],
        [ "p"; "s"; "w" ],
        g_w @ g_p 30 @ g_s20
        @ program
            ("w() @ id()"
            :: List.concat
                 (List.init 30 (fun i -> [ Printf.sprintf "s(%d) @ id()" ((i * 3) + 7); "p() @ id()" ]))) );
      ( "T12 30 looped",
        [],
        [ "p"; "s"; "w" ],
        g_w @ g_p 30 @ g_s20
        @ program [ "w() @ id()"; "for 0 <= i < 30:"; "  s(i*3 + 7) @ id()"; "  p() @ id()" ] );
      (* the record whose index is the sentinel's (max_int - 4), and a parity after it *)
      ( "X sentinel-index record",
        [],
        [ "x"; "y"; "z" ],
        g_x @ g_y @ g_z @ program ~c:"4611686018427387900" [ "x() @ id()"; "z() @ id()"; "y() @ id()" ] );
      ( "X2 sentinel-index record read after a later store of another record",
        [],
        [ "x"; "y"; "z5" ],
        g_x @ g_y
        @ gadget "gadget z5[q: 9, c: 4611686018427387900]():" (tof 5 3 @ [ "measure (5) ↦ c[9]" ])
        @ program ~c:"4611686018427387900" [ "x() @ id()"; "z5() @ id()"; "y() @ id()" ] );
      ( "X3 an index one below the sentinel",
        [],
        [ "x"; "y"; "z5" ],
        gadget "gadget x[q: 9, c: 4611686018427387900]():"
          (tof 3 0 @ [ "measure (2) ↦ c[4611686018427387898]" ])
        @ gadget "gadget y[q: 9, c: 4611686018427387900]():"
            [ "when c[4611686018427387898]:"; "  CCX(6, 7, 8)" ]
        @ gadget "gadget z5[q: 9, c: 4611686018427387900]():" (tof 5 3 @ [ "measure (5) ↦ c[9]" ])
        @ program ~c:"4611686018427387900" [ "x() @ id()"; "z5() @ id()"; "y() @ id()" ] );
      (* a parity guard around a call of a separate unit that stores *)
      ( "B parity guard around a storing unit",
        [],
        [ "s"; "h" ],
        g_s @ g_h
        @ program
            (List.init 4 (fun i -> Printf.sprintf "s(%d) @ id()" ((i * 3) + 7)) @ [ parity 4; "  h() @ id()" ])
      );
    ]
  in
  List.iter
    (fun (name, decompose, macros, lines) ->
      let t f = try string_of_int (f ()) with e -> "EXN " ^ Printexc.to_string e in
      let w f =
        t (fun () ->
            let lp = Unit_forms.create `Generate in
            (Layer_runtime.prog ~lp ~wide_parity:2 ~decompose ~services
               ~macros:(List.map (fun m -> (m, "tof")) macros)
               ~point:[]
               ~arrays:(fun _ _ -> None)
               ~unknown_tables:[] (f ()))
              .ticks)
      in
      Printf.printf "REVIEW5 %s: exact=%s wide=%s\n%!" name
        (t (fun () -> (snd (r5_run ~decompose macros lines)).ticks))
        (w (fun () -> parse lines)))
    cases;
  List.iteri
    (fun i (name, decompose, macros, lines) ->
      let d =
        try
          let lp, r = r5_run ~decompose macros lines in
          let certs =
            List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) lp.Unit_forms.certificates [])
          in
          Printf.sprintf "%d/%d/%s" r.ticks (List.length certs)
            (Digest.to_hex (Digest.string (Marshal.to_string certs [])))
        with e -> Printexc.to_string e
      in
      Printf.printf "REVIEW5D %d %s: %s\n%!" i name d)
    cases;
  (* X2 as a check: without the option the record of the sentinel's index is a record
     as any other (y reads it at 30 and ends at 40, z5 ends at 50, as at 8abf1c6ba);
     with it, that index is refused *)
  let _, decompose, macros, lines =
    List.find (fun (n, _, _, _) -> String.length n >= 3 && String.sub n 0 3 = "X2 ") cases
  in
  let e = (snd (r5_run ~decompose macros lines)).ticks in
  check
    (Printf.sprintf
       "prog: the record of the sentinel's index, without wide parities, is a record as any other: 50 (got \
        %d)"
       e)
    (e = 50);
  refuses "prog wide: a record of the sentinel's index" (fun () ->
      (Layer_runtime.prog ~lp:(Unit_forms.create `Generate) ~wide_parity:2 ~decompose ~services
         ~macros:(List.map (fun m -> (m, "tof")) macros)
         ~point:[]
         ~arrays:(fun _ _ -> None)
         ~unknown_tables:[] (parse lines))
        .ticks)

let () = finish "program layer"
