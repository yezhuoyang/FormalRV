(* `record-cases` (Sysc_record_cases): a guard and the negated guard on one band, as the expansion writes them,
   become one record case whose arms are the two guards; other shapes stay as they are. *)
open Formalrv_compile
open Sysc_ir

let checks = ref 0

let check label ok =
  incr checks;
  if not ok then failwith ("record_cases: " ^ label)

let b k = [ BQ (Rec, Gexpr.Lit k, Gexpr.Lit 1) ]
let read k = Op (Frame (b k, []))
let body = For ("i", Gexpr.Lit 0, Gexpr.Lit 2, Skip)

let () =
  Sysc_record_cases.reset ();
  (* the expansion's form: a read of the band before each guard *)
  let src = seq_all [ read 0; Guard (b 0, body); read 0; GuardNot (b 0, Skip) ] in
  (match items (Sysc_record_cases.apply src) with
  | [
   Op (Frame (r, []));
   Cases (Gexpr.Var v, [ (1, Guard (g, _)); (0, Seq (Op (Frame (r0, [])), GuardNot (g', Skip))) ]);
  ] ->
      check "one read, then the case" (r = b 0 && r0 = b 0 && g = b 0 && g' = b 0);
      check "a fresh selector" (String.length v > 8 && String.sub v 0 8 = "rv_rcase")
  | _ -> check "the pair is a case" false);
  check "counted" (!Sysc_record_cases.count = 1);
  (* the bare pair, and a nest: the tree of case-rotations *)
  let nest =
    seq_all [ Guard (b 1, seq_all [ Guard (b 2, Skip); GuardNot (b 2, Skip) ]); GuardNot (b 1, Skip) ]
  in
  (match Sysc_record_cases.apply nest with
  | Cases (_, [ (1, Guard (_, Cases (_, [ (1, _); (0, _) ]))); (0, GuardNot _) ]) -> check "nested" true
  | _ -> check "nested pairs are cases" false);
  (* not a pair: other bands, the wrong order, a statement between *)
  let same p = Sysc_record_cases.apply p = p in
  check "other bands" (same (seq_all [ Guard (b 0, Skip); GuardNot (b 1, Skip) ]));
  check "negated first" (same (seq_all [ GuardNot (b 0, Skip); Guard (b 0, Skip) ]));
  check "a statement between" (same (seq_all [ Guard (b 0, Skip); body; GuardNot (b 0, Skip) ]));
  Sysc_record_cases.reset ();
  check "reset" (!Sysc_record_cases.count = 0);
  Printf.printf "record_cases: %d checks\n" !checks
