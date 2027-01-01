open Formalrv_compile
open Gexpr

let check name p = if not p then failwith ("target loop bounds: " ^ name)

(* Independent total Nat evaluator matching Lean, without changing the witness
   evaluator's documented division-by-zero diagnostics. Test inputs are small. *)
let rec eval env = function
  | Lit n -> n
  | Var v -> List.assoc v env
  | Add (a, b) -> eval env a + eval env b
  | Sub (a, b) -> max 0 (eval env a - eval env b)
  | Mul (a, b) -> eval env a * eval env b
  | Pow (a, b) ->
      let rec pow n = if n = 0 then 1 else eval env a * pow (n - 1) in
      pow (eval env b)
  | Div (a, b) ->
      let d = eval env b in
      if d = 0 then 0 else eval env a / d
  | Mod (a, b) ->
      let d = eval env b in
      if d = 0 then eval env a else eval env a mod d
  | Arr (name, i) -> List.assoc (Printf.sprintf "%s[%d]" name (eval env i)) env
  | TableMax (name, b) ->
      List.init (eval env b) (fun i -> List.assoc (Printf.sprintf "%s[%d]" name i) env)
      |> List.fold_left max 0
  | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e

let bound env lo hi expr =
  match bound_over ~v:"i" ~lo:(Lit lo) ~hi:(Lit hi) expr with
  | None -> failwith "target loop bounds: expected a supported envelope"
  | Some upper ->
      check "binder eliminated" (not (mentions "i" upper));
      for i = lo to hi - 1 do
        check "each trip fits its slot" (eval (("i", i) :: env) expr <= eval env upper)
      done

let () =
  let inverse = Div (Lit 1, Var "i") in
  bound [] 0 2 inverse;
  bound [] 0 2 (Sub (Lit 2, inverse));
  for modulus = 0 to 5 do
    bound [ ("m", modulus) ] 0 6 (Mod (Add (Var "i", Lit 9), Var "m"));
    for lo = 0 to 3 do
      bound [ ("m", modulus) ] lo 8 (Div (Lit 20, Add (Var "i", Var "m")))
    done
  done;
  bound [] 0 4 (Mod (Pow (Var "i", Var "i"), Lit 2));
  check "captured range endpoint refused" (bound_over ~v:"i" ~lo:(Lit 0) ~hi:(Var "i") inverse = None);
  let sum = Sum ("k", Lit 3, Add (Var "i", Var "k")) in
  check "an endpoint that a sum would capture refused"
    (bound_over ~v:"i" ~lo:(Lit 0) ~hi:(Var "k") sum = None
    && bound_over ~v:"i" ~lo:(Lit 0) ~hi:(Var "n") sum <> None);
  let table = [ ("table[0]", 2); ("table[1]", 19); ("table[2]", 1); ("table[3]", 7) ] in
  bound table 0 3 (Arr ("table", Var "i"));
  bound table 0 4 (TableMax ("table", Var "i"));
  check "table maximum is exact" (idx_eval (fun key -> List.assoc key table) (TableMax ("table", Lit 3)) = 19);
  check "empty table maximum reads no entries"
    (idx_eval (fun _ -> assert false) (TableMax ("table", Lit 0)) = 0);
  check "table maximum retains syntax" (pp (TableMax ("table", Var "n")) = "tablemax(table, n)");
  check "symbolic zero modulus needs a dividend bound"
    (bound_over ~v:"i" ~lo:(Lit 0) ~hi:(Lit 3) (Mod (Pow (Var "i", Var "i"), Var "m")) = None);
  (* Exercise shared traversal changes with an independent total-Nat evaluator,
     including zero denominators, shrinking expressions, tables and substitution. *)
  let random = Random.State.make [| 9739; 2026; 91 |] in
  let rec sample depth =
    if depth = 0 then List.nth [ Lit 0; Lit 2; Var "i"; Var "x"; Var "m" ] (Random.State.int random 5)
    else
      let a = sample (depth - 1) and b = sample (depth - 1) in
      match Random.State.int random 9 with
      | 0 -> Add (a, b)
      | 1 -> Sub (a, b)
      | 2 -> Mul (a, b)
      | 3 -> Div (a, b)
      | 4 -> Mod (a, b)
      | 5 -> Pow (a, Lit (Random.State.int random 3))
      | 6 -> Arr ("table", Mod (a, Lit 4))
      | 7 -> TableMax ("table", Mod (a, Lit 5))
      | _ -> Add (a, a)
  in
  let bounds_checked = ref 0 and substitutions_checked = ref 0 in
  let random_envelopes () =
    for _ = 1 to 250 do
      let expression = sample 3 in
      let substituted = subst_idx [ ("i", Var "x"); ("x", Var "i") ] expression in
      for lo = 0 to 3 do
        match extremes ~v:"i" ~lo:(Lit lo) ~hi:(Lit 5) expression with
        | None -> failwith "supported random envelope was refused"
        | Some (low, high) ->
            assert ((not (mentions "i" low)) && not (mentions "i" high));
            for x = 0 to 3 do
              for m = 0 to 3 do
                for i = lo to 4 do
                  let env = [ ("i", i); ("x", x); ("m", m) ] @ table in
                  let value = eval env expression in
                  check "random lower envelope" (eval env low <= value);
                  check "random upper envelope" (value <= eval env high);
                  incr bounds_checked;
                  check "simultaneous substitution semantics"
                    (eval env substituted = eval ([ ("i", x); ("x", i) ] @ env) expression);
                  incr substitutions_checked
                done
              done
            done
      done
    done
  in
  random_envelopes ();
  (* The opt-in tight division must stay a sound envelope for every divisor,
     including zero, and must actually divide a binder-free piece count. *)
  let piece_count = Div (Add (Var "b", Add (Var "g", Var "i")), Var "g") in
  let loose = bound_over ~v:"i" ~lo:(Lit 0) ~hi:(Lit 3) piece_count in
  Gexpr.tight_division := true;
  random_envelopes ();
  for g = 0 to 5 do
    for b = 0 to 7 do
      bound [ ("g", g); ("b", b) ] 0 3 piece_count
    done
  done;
  (match (loose, bound_over ~v:"i" ~lo:(Lit 0) ~hi:(Lit 3) piece_count) with
  | Some loose, Some tight ->
      let env = [ ("g", 1024); ("b", 2048) ] in
      check "tight division is exact on a binder-free divisor" (eval env tight = (2048 + 1024 + 2) / 1024);
      check "default division bound is unchanged and looser" (eval env loose = 2048 + 1024 + 2)
  | _ -> failwith "target loop bounds: piece count needs an envelope");
  Gexpr.tight_division := false;
  Printf.printf
    "target loop bounds: %d total-Nat envelopes (default and tight division) and %d simultaneous \
     substitutions, including tables and zero division/remainder, passed\n"
    !bounds_checked !substitutions_checked
