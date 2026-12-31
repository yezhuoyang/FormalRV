open Formalrv_compile
open Gexpr
module C = Canon_service

let check label condition = if not condition then failwith ("canonical sharing: " ^ label)

let () =
  let random = Random.State.make [| 2026; 9; 24 |] in
  let rec term depth =
    if depth = 0 then if Random.State.bool random then Lit (Random.State.int random 10) else Var "x"
    else
      let a = term (depth - 1) and b = term (depth - 1) in
      match Random.State.int random 9 with
      | 0 -> Add (a, b)
      | 1 -> Sub (a, b)
      | 2 -> Mul (a, b)
      | 3 -> Div (a, b)
      | 4 -> Mod (a, b)
      | 5 -> Pow (a, b)
      | 6 -> Arr ("table", a)
      | 7 -> TableMax ("table", a)
      | _ -> IfLt (a, b, b, a)
  in
  for _ = 1 to 400 do
    let source = term 4 in
    let protocol = C.enc source in
    let cold = C.decode protocol and warm = C.decode protocol in
    check "exact protocol round trip" (cold = source && C.enc cold = protocol);
    check "repeated reply shares its exact tree" (cold == warm)
  done;
  let left = C.decode "(+ (- (v clock) (v offset)) (l 2))" in
  let right = C.decode "(+ (- (v clock) (v offset)) (l 3))" in
  (match (left, right) with
  | Add (a, Lit 2), Add (b, Lit 3) -> check "distinct answers share their common prefix" (a == b)
  | _ -> failwith "decoded shape");
  for i = 0 to C.decoded_node_limit + 10 do
    ignore (C.decode (Printf.sprintf "(v turnover%d)" i));
    check "retained node budget" (C.Decoded_nodes.length C.decoded_nodes <= C.decoded_node_limit)
  done;
  check "old trees remain exact after turnover" (C.enc left = "(+ (- (v clock) (v offset)) (l 2))");
  check "fresh decoding after turnover" (C.decode (C.enc left) = left);
  if not (C.available ()) then begin
    print_endline "canonical sharing: decoder controls passed; verified service unavailable";
    exit 0
  end;
  let input = Add (Mul (Var "x", Lit 2), Add (Lit 7, Var "x")) in
  let cold = C.canon input in
  for _ = 1 to 100 do
    check "warm canonical answers share" (C.canon input == cold)
  done;
  C.Decoded_nodes.clear C.decoded_nodes;
  check "cold/warm canonical structures agree" (C.canon input = cold);
  let a = Sum ("i", Lit 3, Add (Var "i", Lit 1)) in
  let b = Sum ("j", Lit 7, Add (Var "j", Lit 2)) in
  check "first sum restored" (C.canon a = a);
  check "same placeholder reply restores the second sum" (C.canon b = b);
  check "sum bounds and bodies are still normalized"
    (C.canon (Sum ("i", Add (Lit 1, Lit 2), Add (Lit 0, Var "i"))) = Sum ("i", Lit 3, Var "i"));
  let unsupported = RecBand (Lit 0, Lit 0, Lit 1) in
  check "unsupported expression unchanged" (C.canon unsupported == unsupported);
  check "invalid identifier unchanged" (C.canon (Var "bad name") = Var "bad name");
  print_endline
    "canonical sharing: 400 exact protocol/cold/warm cases, 65547 turnover controls, cross-reply sharing and \
     verified-service/sum restoration passed"
