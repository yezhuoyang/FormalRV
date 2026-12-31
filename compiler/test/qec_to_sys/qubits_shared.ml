(* Sysc_qubits (`derive-contracts`): the instances of a gadget that differ only in addresses share
   one walk.

   - `address_formals`: a formal is an address when every occurrence of it is a term, by itself, of
     a site's index or of the base of a record band an operation writes or reads.  Controls: each
     other occurrence (a time, a count, a product, a difference, a range that does not carry it at
     both ends, a width, a band's length, a loop bound, a guard, a selector, an argument, the span)
     makes it read.
   - `held_at`: two boxes of a gadget that calls nothing, alike in the formals that are read, get
     one walk and the same value; a box that differs in a read formal is walked and differs.
   - a gadget that calls is never shared.
   - `trips_alike`: a loop walked trip by trip whose body and step read nothing of the binder (it
     stands in addresses, at any stride) has one trip walked.  Controls: a count, a time, a step,
     an argument, an inner bound or a width that reads the binder; such a loop is walked trip by
     trip and holds what its largest trip holds.
   - SYSC_QUBITS_CHECK=1 walks every instance and every trip, finds the same values, and stops on
     a shared value that is not the walk's and on a trip that is not the first. *)
open Formalrv_compile
open Gexpr
module S = Sys_ast

let check label ok = if not ok then failwith ("qubits shared: " ^ label)
let zero = { S.t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 }

let gadget ?(span = Lit 100) name formals body =
  { S.gname = name; gformals = formals; gspan = span; gbody = S.seq_all body; gtotals = zero }

let anc e = S.site_at S.RAnc e
let data e = S.site_at S.RData e
let syn base len = { S.rreg = S.CSyn; rbase = base; rlen = len }

let op ?(at = Lit 0) ?(sites = []) ?(work = []) ?(writes = []) kind =
  S.Op (S.mk ~at ~sites ~work ~writes kind)

let v x = Var x
let ( +: ) a b = Add (a, b)

(* one round on a block: an ancilla requested, a gate, a measurement into a record, the release *)
let round ?(time = Lit 0) ?(count = Lit 1) ?(a = v "abase" +: Lit 3) ?(d = v "dbase" +: Lit 2)
    ?(band = syn (v "cbase" +: Lit 1) (Lit 1)) () =
  [
    op ~at:time ~sites:[ anc a ] (S.RequestAncilla count);
    op ~at:(Lit 10) ~sites:[ data d; anc a ] (S.Gate2q "CNOT");
    op ~at:(Lit 20) ~sites:[ anc a ] ~writes:[ band ] (S.Measure S.BZ);
    op ~at:(Lit 30) ~sites:[ anc a ] (S.ReleaseAncilla count);
  ]

let formals = [ "dbase"; "abase"; "cbase"; "n" ]
let ctx gadgets = Qubit_scopes.make ~params:[] ~patch:None ~hold:(fun _ -> Some (Lit 10)) gadgets

let flags ?span body =
  let g = gadget ?span "h" formals body in
  Qubit_scopes.address_formals (ctx [ g ]) g

let address ?span body name = List.assoc name (List.combine formals (flags ?span body))

let () =
  (* the analysis *)
  check "the three bases of a round are addresses, the unused formal too"
    (flags (round ()) = [ true; true; true; true ]);
  let read label ?span body name = check (label ^ " reads " ^ name) (not (address ?span body name)) in
  let still label ?span body name =
    check (label ^ " leaves " ^ name ^ " an address") (address ?span body name)
  in
  read "a time" (round ~time:(v "abase") ()) "abase";
  read "a count" (round ~count:(v "n") ()) "n";
  still "a count" (round ~count:(v "n") ()) "abase";
  read "a product in a site" (round ~a:(Mul (Lit 2, v "abase")) ()) "abase";
  read "a difference in a site" (round ~a:(Sub (v "abase", Lit 1)) ()) "abase";
  read "a table index in a site" (round ~d:(v "dbase" +: Arr ("T", v "abase")) ()) "abase";
  read "a band's length" (round ~band:(syn (v "cbase") (v "n")) ()) "n";
  still "a band's base" (round ~band:(syn (v "cbase") (v "n")) ()) "cbase";
  read "a band's base under a product" (round ~band:(syn (Mul (v "cbase", Lit 2)) (Lit 1)) ()) "cbase";
  (* a range: carried at both ends, the width read; at one end only, read *)
  let range lo hi = [ op ~sites:[ { (anc lo) with S.shi = Some hi } ] (S.RequestAncilla (Lit 4)) ] in
  still "a range shifted at both ends" (range (v "abase") (v "abase" +: v "n")) "abase";
  read "a range shifted at both ends: its width" (range (v "abase") (v "abase" +: v "n")) "n";
  read "a range shifted at one end" (range (v "abase") (Lit 9)) "abase";
  read "a range shifted at one end" (range (Lit 0) (v "abase")) "abase";
  let ws = [ op ~work:[ { (anc (v "abase")) with S.shi = Some (v "abase" +: v "n") } ] (S.RequestMagic 0) ] in
  still "a workspace shifted at both ends" ws "abase";
  read "a workspace: its width" ws "n";
  read "a loop bound" [ S.ForRange ("i", Lit 0, v "abase", Lit 40, S.seq_all (round ())) ] "abase";
  read "a loop step" [ S.ForRange ("i", Lit 0, Lit 3, v "abase", S.seq_all (round ())) ] "abase";
  read "a loop that binds the name again"
    [ S.ForRange ("abase", Lit 0, Lit 3, Lit 40, S.seq_all (round ())) ]
    "abase";
  still "a loop"
    [ S.ForRange ("i", Lit 0, Lit 3, Lit 40, S.seq_all (round ~a:(v "abase" +: v "i") ())) ]
    "abase";
  read "a guard" [ S.Guard ([ syn (v "cbase") (Lit 1) ], S.seq_all (round ())) ] "cbase";
  read "a selector" [ S.Case (v "abase", [ (0, S.seq_all (round ())) ]) ] "abase";
  read "an argument" [ S.Call ("k", [ v "abase" ], Lit 0) ] "abase";
  read "a call's time" [ S.Call ("k", [], v "abase") ] "abase";
  read "the span" ~span:(v "abase") (round ()) "abase";
  (* one walk for the boxes that differ in addresses *)
  let h = gadget "h" [ "abase"; "n" ] (round ~count:(v "n") ()) in
  let caller = gadget "caller" [ "abase"; "n" ] [ S.Call ("h", [ v "abase"; v "n" ], Lit 0) ] in
  let box a n = [ Sysc_box.point a; Sysc_box.point n ] in
  let walk_all () =
    let c = ctx [ h; caller ] in
    let r = List.map (fun (a, n) -> Qubit_events.held_at c h (box a n)) [ (0, 2); (7, 2); (7, 3); (40, 3) ] in
    (c, r)
  in
  let c, r = walk_all () in
  (match r with
  | [ p; q; s; t ] ->
      check "two boxes alike but for an address hold the same" (p = q && s = t);
      check "a box that differs in a count holds its own" (p.Qubit_scopes.peak = 2 && s.Qubit_scopes.peak = 3);
      check "one walk per box of the read formals" (Hashtbl.length c.Qubit_scopes.shared = 2);
      check "every box is recorded as an instance" (Hashtbl.length c.Qubit_scopes.memo = 4)
  | _ -> assert false);
  check "a gadget that calls is not shared" (Qubit_scopes.shared_key c caller (box 0 2) = None);
  ignore (Qubit_events.held_at c caller (box 0 2));
  ignore (Qubit_events.held_at c caller (box 9 2));
  check "each box of a caller is walked: its calls carry the addresses"
    (match Hashtbl.find_opt c.Qubit_scopes.memo ("caller", box 9 2) with
    | Some (Ok k) -> k.Qubit_scopes.calls = [ ("h", box 9 2) ]
    | _ -> false);
  (* trips alike *)
  let strided =
    S.seq_all
      (round
         ~a:(v "abase" +: Mul (Lit 14, v "i"))
         ~d:(v "dbase" +: v "i")
         ~band:(syn (v "cbase" +: Mul (Lit 2, v "i")) (Lit 1))
         ())
  in
  let growing = S.seq_all (round ~count:(v "i" +: Lit 1) ()) in
  let loop ?(per = Lit 40) body = S.ForRange ("i", Lit 0, Lit 3, per, body) in
  let c0 = ctx [] in
  let alike ?(per = Lit 40) body = Qubit_scopes.trips_alike c0 (loop ~per body) "i" per body in
  check "trips at a stride of addresses are alike" (alike strided);
  check "a count that reads the binder" (not (alike growing));
  check "a time that reads the binder" (not (alike (S.seq_all (round ~time:(v "i") ()))));
  check "a step that reads the binder" (not (alike ~per:(v "i") strided));
  check "an argument that reads the binder" (not (alike (S.Call ("h", [ v "i"; Lit 1 ], Lit 0))));
  check "an inner bound that reads the binder" (not (alike (S.ForRange ("j", Lit 0, v "i", Lit 1, strided))));
  check "a width that reads the binder"
    (not (alike (op ~work:[ { (anc (Lit 0)) with S.shi = Some (v "i") } ] (S.RequestMagic 0))));
  let bases = [ "abase"; "dbase"; "cbase" ] in
  let same_loop = loop strided and grow_loop = loop growing in
  let ga = gadget "ga" bases [ same_loop ] and gg = gadget "gg" bases [ grow_loop ] in
  let zeros = [ Sysc_box.point 0; Sysc_box.point 0; Sysc_box.point 0 ] in
  let trips () =
    let c = ctx [ ga; gg ] in
    (c, Qubit_events.held_at c ga zeros, Qubit_events.held_at c gg zeros)
  in
  let ct, a1, g1 = trips () in
  check "three trips alike, one after another, hold what one holds"
    (a1.Qubit_scopes.peak = 1 && a1.Qubit_scopes.net = 0);
  check "trips that grow hold what the largest holds" (g1.Qubit_scopes.peak = 3 && g1.Qubit_scopes.net = 0);
  check "the two loops are told apart"
    (Qubit_scopes.Loop.find_opt ct.Qubit_scopes.alike same_loop = Some true
    && Qubit_scopes.Loop.find_opt ct.Qubit_scopes.alike grow_loop = Some false);
  (* the equivalence switch *)
  Unix.putenv "SYSC_QUBITS_CHECK" "1";
  let _, a2, g2 = trips () in
  check "with the check every trip is walked and holds the same" (a2 = a1 && g2 = g1);
  let wrong = ctx [ ga; gg ] in
  Qubit_scopes.Loop.replace wrong.Qubit_scopes.alike grow_loop true;
  check "the check stops on a trip that is not the first"
    (match Qubit_events.held_at wrong gg zeros with _ -> false | exception Failure _ -> true);
  let cc, rc = walk_all () in
  check "with the check every instance is walked and holds the same"
    (rc = r && Hashtbl.length cc.Qubit_scopes.shared = 2);
  let bad = ctx [ h; caller ] in
  let p = Qubit_events.held_at bad h (box 0 2) in
  (match Qubit_scopes.shared_key bad h (box 5 2) with
  | Some key ->
      Hashtbl.replace bad.Qubit_scopes.shared key { p with Qubit_scopes.peak = p.Qubit_scopes.peak + 1 }
  | None -> failwith "qubits shared: `h` is not shared");
  check "the check stops on a shared value that is not the walk's"
    (match Qubit_events.held_at bad h (box 5 2) with _ -> false | exception Failure _ -> true);
  Unix.putenv "SYSC_QUBITS_CHECK" "0";
  print_endline
    "ok   qubits shared: address formals and their controls; one walk per box of the read formals; trips \
     alike; the check"
