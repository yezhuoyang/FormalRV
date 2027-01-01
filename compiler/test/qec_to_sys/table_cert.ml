(* `table-cert` (Sysc_table_cert): a bit-by-bit word write of a bounded table runs its certified set bits.

   The rewritten nest, executed over the certificate's tables, must run the trips the original runs over the
   words the certificate describes (the same bit indices, in the same order); a nest of another shape, or of
   another width, is left as it was. *)
open Formalrv_compile
open Gexpr
open Sysc_ir

let checks = ref 0

let check name ok =
  incr checks;
  if not ok then (
    Printf.eprintf "FAIL %s\n" name;
    exit 1)

let words = [| 9; 4; 0; 15 |]
let width = 4

let pop =
  Array.map
    (fun v ->
      let c = ref 0 in
      for b = 0 to width - 1 do
        if (v lsr b) land 1 = 1 then incr c
      done;
      !c)
    words

let pos =
  Array.concat
    (Array.to_list
       (Array.map
          (fun v ->
            let set =
              List.filter (fun b -> (v lsr b) land 1 = 1) (List.init width (fun b -> width - 1 - b))
            in
            Array.of_list (set @ List.init (width - List.length set) (fun _ -> 0)))
          words))

let bit e k = Mod (Div (Arr ("T", e), Pow (Lit 2, Sub (Sub (Var "W", Lit 1), Var k))), Lit 2)

let nest ?(e = Var "e") ?(body = fun k -> Op (G1 ("H", QD (Add (Var "base", Var k))))) () =
  For
    ( "k",
      Lit 0,
      Var "W",
      seq_all [ For ("r", Lit 0, bit e "k", body "k"); For ("r2", Lit 0, Sub (Lit 1, bit e "k"), Skip) ] )

let value_of env e =
  match fold (subst_env (List.map (fun (k, v) -> (k, Lit v)) env) e) with Lit n -> Some n | _ -> None

(* the qubits a program's H gates touch, in order, with T's words and the listing tables known *)
let rec run env (p : prog) : int list =
  let ev e =
    let cell x =
      match String.index_opt x '[' with
      | Some i ->
          let t = String.sub x 0 i and k = int_of_string (String.sub x (i + 1) (String.length x - i - 2)) in
          if t = "T" then words.(k) else (Hashtbl.find Sys_ast.listing_tables t).(k)
      | None -> raise Not_found
    in
    idx_eval cell (fold (subst_env (List.map (fun (k, v) -> (k, Lit v)) env) e))
  in
  match p with
  | Skip -> []
  | Seq _ -> List.concat_map (run env) (items p)
  | Op (G1 (_, QD e)) -> [ ev e ]
  | For (v, lo, hi, b) ->
      List.concat_map
        (fun i -> run ((v, i) :: env) b)
        (List.init (max 0 (ev hi - ev lo)) (fun i -> ev lo + i))
  | _ -> failwith "unexpected statement"

let () =
  Sysc_table_cert.reset ();
  let named =
    Sysc_table_cert.configure
      ~scalars:[ ("TcertBase", 0); ("TcertWidth", width) ]
      ~tables:[ ("Tpop", pop); ("Tpos", pos) ]
      ~texts:[ ("TcertMd5", "00ff") ]
  in
  check "the point's certificate is read" (named = [ "T" ]);
  check "its tables are listing tables"
    (Hashtbl.mem Sys_ast.listing_tables "rvPop_T" && Hashtbl.mem Sys_ast.listing_tables "rvPos_T_4");
  check "the listing names it with T's digest"
    (List.mem "certificate T pop=rvPop_T pos=rvPos_T_4 base=0 width=4 md5=00ff" !Sys_ast.certificates);
  let value e = value_of [ ("W", width) ] e in
  let original = nest () in
  let rewritten = Sysc_table_cert.apply ~value original in
  check "the nest is rewritten" (!Sysc_table_cert.rewritten = 1 && rewritten <> original);
  check "one trip per set bit"
    (match rewritten with For (_, Lit 0, Arr ("rvPop_T", _), _) -> true | _ -> false);
  Array.iteri
    (fun e _ ->
      let env = [ ("e", e); ("W", width); ("base", 100) ] in
      check
        (Printf.sprintf "word %d: the same trips in the same order" e)
        (run env original = run env rewritten))
    words;
  (* left as they were *)
  let left0 = !Sysc_table_cert.left in
  let moving = nest ~e:(Add (Var "e", Var "k")) () in
  check "an index that moves with the bit is left" (Sysc_table_cert.apply ~value moving = moving);
  let reads_r = nest ~body:(fun k -> Op (G1 ("H", QD (Add (Var k, Var "r"))))) () in
  check "a body that reads the presence binder is left" (Sysc_table_cert.apply ~value reads_r = reads_r);
  let wide = Sysc_table_cert.apply ~value:(fun e -> value_of [ ("W", 8) ] e) original in
  check "another width is left" (wide = original);
  check "each refusal is counted" (!Sysc_table_cert.left = left0 + 3);
  let other =
    For
      ( "k",
        Lit 0,
        Var "W",
        For
          ( "r",
            Lit 0,
            Mod (Div (Arr ("U", Var "e"), Pow (Lit 2, Sub (Sub (Var "W", Lit 1), Var "k"))), Lit 2),
            Skip ) )
  in
  check "an uncertified table is left" (Sysc_table_cert.apply ~value other = other);
  check "a certificate of the wrong length is refused"
    (try
       ignore
         (Sysc_table_cert.configure
            ~scalars:[ ("TcertBase", 0); ("TcertWidth", width) ]
            ~tables:[ ("Tpop", pop); ("Tpos", Array.sub pos 0 3) ]
            ~texts:[]);
       false
     with Refused _ -> true);
  Sysc_table_cert.reset ();
  check "reset forgets the certificates" (Sysc_table_cert.apply ~value original = original);
  Printf.printf "table cert: %d checks passed\n" !checks
