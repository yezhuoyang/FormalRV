(* Corner cases of the `.prog` language, each in a program of a few lines.  An accepted program must compile to one
   with the same meaning (`Comparison`); a refused one must be refused with a message that says what is wrong. *)

let header =
  {|code surface d=3
params n, m
witness n=3, m=1
map id()(i) = i
map shift(b)(i) = b + i
map back(b)(i) = b - i
map stride(b, s)(i) = b + s * i
map pair(a, b) = [a, b]
map triple(a, b, c) = [a, b, c]
|}

let reader =
  {|
gadget read[q: 2, c: 2](cb):
  CX(0, 1)
  measure 1 -> c[cb]
  when c[cb]:
    X(1)
  H(0)
  measure 0 -> c[cb + 1]
|}

let turn =
  {|
gadget turn[q: 3](a):
  H(a)
  CCX(0, 1, 2)
  Rz(a, 2)
  for 0 <= i < 2:
    CX(i, i + 1)
    Rz(i + 1, i + 1)
|}

let accepted =
  [
    ( "a wire that only the first trip reaches, where the inner loop runs",
      {|
program[q: 4]:
  for 0 <= i < n:
    for i <= j < 1:
      H(2 * i + 1)
|} );
    ( "blocks whose gates cancel",
      {|
program[q: 3, c: 2]:
  H(0)
  measure 0 -> c[0]
  for 0 <= i < n:
    X(i)
    X(i)
  when c[0]:
    Z(1)
    Z(1)
  when ⊕ v < 1 . (c[v] ∧ v % 2 = 0):
    H(2)
    H(2)
  if n < 2:
    CX(0, 1)
    CX(0, 1)
  else:
    X(2)
    X(2)
  for n > i ≥ 0:
    if i < 1:
      X(2)
      X(2)
    else:
      Rz(i, 3)
|}
    );
    ( "a call placed by a table, of a gadget that measures",
      reader ^ "program[q: 4, c: 2]:\n  read(0) @ pair(3, 1)\n" );
    ( "calls placed backwards and with a stride",
      turn ^ "program[q: 5]:\n  turn(0) @ back(4)\n  turn(1) @ stride(0, 2)\n" );
    ( "a call placed through two placements",
      turn
      ^ {|
gadget outer[q: 4](a):
  turn(a) @ back(3)
  turn(a) @ triple(1, 3, 0)

program[q: 5]:
  outer(1) @ back(4)
  outer(0) @ shift(1)
|}
    );
    ( "a table entry that no wire needs",
      {|
gadget wide[q: m + 1](k):
  if k < 1:
    X(0)
  else:
    CX(0, m)

program[q: 2]:
  wide(0) @ pair(1, 0)
|}
    );
    ( "`<` inside the bound of a loop",
      "program[q: 4]:\n  for (if n < 2 then 1 else 0) <= i < (if m < 2 then n else 1):\n    CX(i, i + 1)\n" );
    ( "conditions of every form",
      {|
gadget choose[q: 2](k):
  if k = 0:
    X(0)
  if k != 1:
    H(1)
  if k < 2:
    CX(0, 1)
  if k >= 1:
    Rz(0, 2)
  if (k + 2) % 2 = 0:
    X(1)
  if (k >> 1) % 2 = 1:
    H(0)

program[q: 2]:
  for 0 <= k < 4:
    choose(k) @ id()
|}
    );
    ( "slots written in any order",
      {|
gadget reversed[q: 3, c: 3](cb):
  for 3 > k >= 0:
    H(k)
    measure k -> c[cb + k]

program[q: 3, c: 5]:
  measure 0 -> c[4]
  measure 1 -> c[0]
  when c[4]:
    X(2)
  reversed(1) @ id()
|}
    );
    ( "the inverse of rotations, loops and calls",
      turn
      ^ {|
gadget outer[q: 3](a):
  Rz(0, 0)
  for 2 > k >= 0:
    turn(k) @ back(2)
  uncompute turn(a) @ id()

program[q: 4]:
  outer(1) @ id()
  H(3)
  CX(3, 0)
  uncompute outer(1) @ shift(1)
|}
    );
    ( "controls inside controls and on calls",
      turn
      ^ {|
gadget guarded[q: 4](a):
  ctrl 3:
    turn(a) @ id()
    H(0)

program[q: 6]:
  ctrl 5:
    guarded(1) @ id()
    ctrl 4:
      CCX(0, 1, 2)
  uncompute guarded(0) @ back(4)
|}
    );
    ( "a loop variable with the name of a parameter, of a formal and of another loop",
      {|
gadget again[q: 4](a, b):
  X(a)
  for 0 <= a < 2:
    CX(a, a + 1)
    for 0 <= a < b:
      CCX(a, a + 1, 3)
  CX(a, a + 1)

program[q: 4]:
  for 0 <= n < 2:
    again(n, 2) @ id()
  X(n)
|}
    );
    ( "a loop variable with the name of a parameter of the width, around records",
      {|
gadget flip[q: 2](a, cb):
  when c[cb]:
    X(a)

program[q: n, c: 2]:
  X(2)
  measure 0 -> c[0]
  measure 2 -> c[1]
  for 0 <= n < 2:
    flip(n, n) @ id()
|}
    );
    ( "a loop that gives its variable to a gadget with a loop over the same name",
      {|
gadget turns[q: 1](k):
  for 0 <= i < k:
    Rz(0, i + k)

gadget rounds[q: 1](k):
  for 0 <= i < k:
    turns(i + 1) @ id()

program[q: 1]:
  for 0 <= i < n:
    rounds(i) @ id()
|}
    );
    ( "rotations by a whole turn, which leave an empty block",
      "program[q: 2]:\n  for 0 <= i < 2:\n    Rz(i, 0)\n    Rz(i, 0)\n  H(0)\n" );
    ("an indentation of four", "program[q: 2]:\n    for 0 <= i < 2:\n        H(i)\n    CX(0, 1)\n");
    ("lines that end as on Windows", "program[q: 2]:\r\n  H(0)\r\n  CX(0, 1)\r\n");
    ( "comments and empty lines",
      "program[q: 2]: # the main program\n\n  # a gate\n  H(0)\n\n      # another\n  CX(0, 1)\n\n" );
    ( "a wire outside the register on trips that the branch leaves out",
      {|
program[q: 3]:
  for 0 <= i < 3:
    for i <= j < 3:
      if j < 1:
        X(2 + i)
|} );
    ( "a slot written on one trip, which the branch chooses",
      {|
program[q: 1, c: 1]:
  for 0 <= i < 2:
    for i <= j < 2:
      if j < 1:
        measure 0 -> c[0]
|}
    );
    ("a loop that does not run", "program[q: 2]:\n  X(0)\n  for 2 <= i < m:\n    X(i)\n  H(1)\n");
  ]

(* Each with a part of its message, which names the line that ends with `#!`. *)
let refused =
  [
    ("a tab", "program[q: 1]:\n\tX(0) #!\n", "tab");
    ("a line between two indentations", "program[q: 1]:\n    X(0)\n  X(0) #!\n", "indent");
    ("no colon", "program[q: 1] #!\n  X(0)\n", ":");
    ( "parameters on a second line",
      "params a,\n  b #!\nprogram[q: 1]:\n  X(0)\n",
      "begin this line with `params` too" );
    ("an empty block", "program[q: 1]:\n  for 0 <= i < 1:\n  X(0)\n", "no statements");
    ("a program without statements", "program[q: 1]:\n", "no statements");
    ("an open parenthesis", "program[q: 1]:\n  X((0) #!\n", "never closed");
    ("an unknown character", "program[q: 1]:\n  X(0) $ #!\n", "$");
    ("an unknown gate", "program[q: 1]:\n  Y7(0) #!\n", "Y7");
    ("an unknown gadget", "program[q: 1]:\n  nothing() @ id() #!\n", "nothing");
    ("an unknown map", turn ^ "program[q: 3]:\n  turn(0) @ nowhere() #!\n", "nowhere");
    ("an unknown name", "program[q: 1]:\n  X(z) #!\n", "z");
    ("too few arguments", turn ^ "program[q: 3]:\n  turn() @ id() #!\n", "turn");
    ("a table of another size", turn ^ "program[q: 3]:\n  turn(0) @ pair(0, 1) #!\n", "3 wires");
    ("two equal wires", "program[q: 2]:\n  CX(1, 1) #!\n", "identical");
    ("a control on its own wire", "program[q: 2]:\n  ctrl 0: #!\n    X(0)\n", "control");
    ("a wire outside the register", "program[q: 2]:\n  X(2) #!\n", "outside the declared register");
    ( "a wire outside the register on a trip that the branch does not leave out",
      "program[q: 3]:\n  for 0 <= i < 3:\n    for 0 <= j < 3:\n      if j < 1:\n        X(2 + i) #!\n",
      "outside the declared register" );
    ( "a placement that puts two wires in one place",
      "gadget pair[q: 2](): #!\n  CX(0, 1)\nprogram[q: 2]:\n  pair() @ back(0)\n",
      "in `pair`, where a call places it: `CX` has two identical operands `0`" );
    ( "a gadget that keeps a record in a fixed slot",
      "gadget keep[q: 1, c: 1](): #!\n  measure 0 -> c[0]\nprogram[q: 1, c: 1]:\n  keep() @ id()\n",
      "fixed one" );
    ( "a slot written twice",
      "program[q: 1, c: 1]:\n  measure 0 -> c[0]\n  measure 0 -> c[0]\n",
      "written twice" );
    ( "a slot of a callee outside the register",
      reader ^ "program[q: 2, c: 3]:\n  read(3) @ id() #!\n",
      "outside the declared register" );
    ( "a slot of a callee in a program without records",
      reader ^ "program[q: 2]:\n  read(0) @ id() #!\n",
      "outside the declared register" );
    ("a measurement under a control", "program[q: 2, c: 1]:\n  ctrl 0: #!\n    measure 1 -> c[0]\n", "control");
    ("the inverse of a measurement", reader ^ "program[q: 2, c: 2]:\n  uncompute read(0) @ id()\n", "measure");
    ( "a gadget that calls itself under a control",
      "gadget self[q: 2](a): #!\n  ctrl 0:\n    H(1)\n    self(a) @ id()\nprogram[q: 2]:\n  self(0) @ id()\n",
      "itself" );
  ]

let marked_line text =
  let rec find n = function
    | [] -> None
    | line :: _ when String.ends_with ~suffix:"#!" line -> Some n
    | _ :: rest -> find (n + 1) rest
  in
  find 1 (String.split_on_char '\n' text)

let () =
  let params = [ ("n", 3); ("m", 1) ] in
  let failures = ref 0 in
  let report name what text =
    incr failures;
    Printf.printf "%s: %s\n%s\n\n" name what text
  in
  let texts =
    ( "a file that begins with the mark of UTF-8",
      "\xEF\xBB\xBF" ^ header ^ "\nprogram[q: 2]:\n  H(0)\n  CX(0, 1)\n" )
    :: List.map (fun (name, body) -> (name, header ^ "\n" ^ body)) accepted
  in
  List.iter
    (fun (name, text) ->
      List.iter
        (fun seed ->
          match Comparison.failure_of_text ~seed ~params text with
          | None -> ()
          | Some failure -> report name (Comparison.describe failure) text
          | exception Formalrv_compile.Prog.Perr m -> report name m text
          | exception Prog_model.Invalid m -> report name ("the test is wrong: " ^ m) text)
        [ 1; 2; 3 ])
    texts;
  List.iter
    (fun (name, body, part) ->
      let text = header ^ "\n" ^ body in
      match Comparison.compile text with
      | _ -> report name "accepted" text
      | exception Formalrv_compile.Prog.Perr m ->
          if not (Formalrv_compile.Prog.contains_sub part m) then report name ("the message is: " ^ m) text
          else begin
            let place =
              match marked_line text with Some n -> Printf.sprintf ".prog:%d: " n | None -> ".prog:"
            in
            if not (Formalrv_compile.Prog.contains_sub place m) then
              report name ("another line in: " ^ m) text
          end
      | exception error -> report name ("not a refusal but " ^ Printexc.to_string error) text)
    refused;
  if !failures > 0 then exit 1;
  Printf.printf "corner cases: %d accepted, %d refused\n" (List.length texts) (List.length refused)
