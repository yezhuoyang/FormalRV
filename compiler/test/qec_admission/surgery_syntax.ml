(* High-rate surgery at the .qec layer (design revision 4): the reader and the
   printer agree on `part` / `system` blocks and the `surgery` / `extract surgery` / `split .. -> c` statements,
   on the design's FourTwoTwo examples, and the reader refuses malformed forms. *)
open Formalrv_compile

let text =
  String.concat "\n"
    [
      "codes:";
      "  FourTwoTwo [[4,2,2]]:";
      "    stab    X[0]X[1]X[2]X[3]";
      "    stab    Z[0]Z[1]Z[2]Z[3]";
      "    logX[0] X[0]X[1]";
      "    logX[1] X[0]X[2]";
      "    logZ[0] Z[0]Z[2]";
      "    logZ[1] Z[0]Z[1]";
      "  part BothZ on FourTwoTwo sites=3 ancilla=1 cokernel=0:";
      "    init |0> a[0,1)";
      "    new Z[0] X[a.0]";
      "    new Z[1] X[a.0]";
      "    new Z[2] X[a.0]";
      "    deform 0 Z[a.0]";
      "    gives[0] Z[0] = new[0] new[2]";
      "    gives[1] Z[1] = new[0] new[1]";
      "    read Z a[0,1)";
      "  part OnlyZ0 on FourTwoTwo sites=2 ancilla=1 cokernel=0:";
      "    init |0> a[0,1)";
      "    new Z[0] X[a.0]";
      "    new Z[2] X[a.0]";
      "    deform 0 Z[a.0]";
      "    gives[0] Z[0] = new[0] new[1]";
      "    by X[1] a[0]";
      "    read Z a[0,1)";
      "  system BothZ1 measures=2 bridges=0:";
      "    slot 0 BothZ";
      "    product[0] 0.gives[0]";
      "    product[1] 0.gives[1]";
      "  system Pair measures=1 bridges=1:";
      "    slot 0..2 OnlyZ0";
      "    product[0] 0.gives[0] 1.gives[0]";
      "    bridge[0] 0.new[0] 1.new[0]";
      "    by X[0.1]X[1.1] 0.a[0] bridge[0]";
      "";
      "program[LogicData: 1, c: 3, ancilla: 6] (FourTwoTwo[1] LogicData):";
      "  alloc ancilla[0,1)";
      "  BothZ1 W0 = surgery Z[LogicData[0][0]] & Z[LogicData[0][1]] on LogicData[0] with ancilla[0,1) -> \
       c[0,2) commuting=proved distinct=proved";
      "  extract surgery W0 rounds=2 using ancilla[1,6) -> syndrome[0,10)";
      "  decode rounds=2 syndrome[0,10)";
      "  decode rounds=2 c[0,2)";
      "  Z[LogicData[0][0]] & Z[LogicData[0][1]] = split W0 -> c[2,3)";
      "";
    ]

let refused name t =
  match Qec_text_input.parse t with
  | _ ->
      Printf.printf "FAIL %s: accepted\n" name;
      exit 1
  | exception Qec_text_operands.Error m -> Printf.printf "refused %s: %s\n" name m

let replace old next t =
  let n = String.length old in
  let rec go i =
    if i + n > String.length t then failwith ("absent: " ^ old)
    else if String.sub t i n = old then
      String.sub t 0 i ^ next ^ String.sub t (i + n) (String.length t - i - n)
    else go (i + 1)
  in
  go 0

let () =
  let f = Qec_text_input.parse text in
  if List.length f.Qec_ast.fsurgery <> 4 then (
    print_endline "FAIL: four declarations expected";
    exit 1);
  let r1 = Qec_print.render f in
  let r2 = Qec_print.render (Qec_text_input.parse r1) in
  if r1 <> r2 then (
    print_endline "FAIL: render is not a fixed point";
    exit 1);
  let lines = String.split_on_char '\n' r1 in
  List.iter
    (fun l ->
      if not (List.mem l lines) then (
        Printf.printf "FAIL: line not printed back: %s\n" l;
        exit 1))
    (List.filter
       (fun l ->
         String.length l > 2
         && String.sub l 0 2 = "  "
         && not (String.length l > 9 && String.sub l 0 9 = "    stab "))
       (String.split_on_char '\n' text));
  print_endline "round trip: every declaration and statement line is printed back exactly";
  refused "a new check with two data sites" (replace "    new Z[1] X[a.0]" "    new Z[1]Z[3] X[a.0]" text);
  refused "a new check acting on an ancilla by Z" (replace "    new Z[1] X[a.0]" "    new Z[1] Z[a.0]" text);
  refused "an unknown part row" (replace "    read Z a[0,1)\n  part" "    read X a[0,1)\n  part" text);
  refused "an empty slot range" (replace "slot 0..2 OnlyZ0" "slot 2..2 OnlyZ0" text);
  refused "a malformed surgery statement"
    (replace " commuting=proved distinct=proved" " commuting=proved" text);
  refused "a bad commuting word"
    (replace "commuting=proved distinct=proved" "commuting=maybe distinct=proved" text);
  print_endline "surgery syntax: ok"
