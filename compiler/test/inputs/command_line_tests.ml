(* The words of a command: what is read, and what a refusal says to someone who misspelt an option. *)

open Formalrv_compile

let read = Command_line.parse ~switches:[ "--canon" ] ~options:[ "-o"; "--opt"; "--maintenance" ]
let words = String.split_on_char ' '

let () =
  let given = read (words "a.qec --opt x,y -o b.sysprog --canon --opt z") in
  assert (Command_line.source given ~suffix:".qec" = "a.qec");
  assert (Command_line.target given ~suffix:".sysprog" = "b.sysprog");
  assert (Command_line.values given "--opt" = [ "x,y"; "z" ]);
  assert (Command_line.switch given "--canon");
  assert (Command_line.value given "--maintenance" = None);
  assert (Command_line.asks_for_help (words "a.qec --help"))

let refusals =
  [
    ("a.qec --maintenence explicit", "there is no option `--maintenence`; did you mean `--maintenance`?");
    ("a.qec --verbose", "there is no option `--verbose`; `--help` lists the options");
    ("a.qec --opt=x", "write `--opt x`, not `--opt=x`");
    ("a.qec -o", "`-o` needs a value; `--help` lists the options");
    ("a.qec -o --canon", "`-o` needs a value; `--help` lists the options");
    ("a.qec", "`-o OUTPUT.sysprog` is missing; `--help` lists the options");
    ("a.qec -o b.txt", "the output is a `.sysprog` file, not `b.txt`; `--help` lists the options");
    ("a.qec -o b.sysprog -o c.sysprog", "`-o` is given twice; `--help` lists the options");
    ("-o b.sysprog", "the input, a `.qec` file, is missing; `--help` lists the options");
    ("a.qppm -o b.sysprog", "the input is a `.qec` file, not `a.qppm`; `--help` lists the options");
    ( "a.qec b.qec -o b.sysprog",
      "there is one input file; `b.qec` is a second one; `--help` lists the options" );
  ]

let () =
  List.iter
    (fun (line, message) ->
      match
        let given = read (words line) in
        (Command_line.target given ~suffix:".sysprog", Command_line.source given ~suffix:".qec")
      with
      | _ -> failwith ("accepted: " ^ line)
      | exception Failure said ->
          if said <> message then failwith (Printf.sprintf "`%s`: %s, not %s" line said message))
    refusals;
  Printf.printf "command lines: one read, %d refused with the word that is wrong\n" (List.length refusals)
