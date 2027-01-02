(* `lp_surgery`, run as a user runs it on the paper's toy code: a window and a star are written, and `certify`
   accepts the written files; damaged files and wrong requests are refused, each with its message and exit
   code. *)
open Test_support

let program = Sys.argv.(1)

let run directory arguments =
  run_program ~log:(Filename.concat directory "log") program (words arguments @ [ "--name"; "T"; "--d"; "4" ])

let expect label (code, text) ~exit_code parts =
  if code <> exit_code then failwith (Printf.sprintf "%s: exit code %d, not %d\n%s" label code exit_code text);
  List.iter
    (fun part -> if not (contains text part) then failwith (label ^ ": no `" ^ part ^ "` in\n" ^ text))
    parts

let admitted = "\"admission_certificate\": \"admitted\""
let statements verdict = "\"statements_certificate\": \"" ^ verdict

(* a command line with one argument that holds spaces *)
let with_products directory command products rest =
  run_program ~log:(Filename.concat directory "log") program
    ((command :: "toy" :: "--products" :: products :: rest) @ [ "--name"; "T"; "--d"; "4" ])

let written_windows directory =
  let file name = Filename.concat directory name in
  let window = file "window.qec" and star = file "star.qec" in
  let small = [ "--layers"; "2"; "--copies"; "3" ] in
  expect "a window"
    (with_products directory "window" "Z0 Z1 & X2" (small @ [ "-o"; window ]))
    ~exit_code:0
    [ admitted; "\"products\": 2, \"also_measured\": 3" ];
  expect "a star"
    (with_products directory "star" "Z3*Z0 & X7*Z0" (small @ [ "-o"; star; "--rounds"; "3" ]))
    ~exit_code:0
    [ admitted; "\"products\": 2"; "\"slots\": 3" ];
  let certify ?(rest = "--systems") path = run directory (String.concat " " [ "certify toy"; path; rest ]) in
  expect "the window read back" (certify window) ~exit_code:0 [ statements "admitted"; admitted ];
  expect "the star read back" (certify star) ~exit_code:0 [ statements "admitted"; admitted; "\"slots\": 3" ];
  expect "the window's part" (certify window ~rest:"--part LPW") ~exit_code:0 [ admitted ];
  expect "a part the file lacks" (certify window ~rest:"--part Other") ~exit_code:1 [ "no part Other in" ];
  let damaged part by =
    let path = file "damaged.qec" in
    let text = replace part by (read_log window) in
    Out_channel.with_open_bin path (fun out -> output_string out text);
    certify path
  in
  expect "fewer decoded rounds than extracted"
    (damaged "decode rounds=4 syndrome" "decode rounds=3 syndrome")
    ~exit_code:1
    [ statements "refused: decode of `W`'s syndrome over 3 rounds, the extraction has 4" ];
  expect "one product fewer than declared"
    (damaged "    product[4] 0.gives[4]\n" "")
    ~exit_code:1
    [ "\"admission_certificate\": \"refused: " ];
  expect "a file without a program"
    (damaged (after (read_log window) "\ngadget " |> Option.get |> ( ^ ) "\ngadget ") "")
    ~exit_code:0
    [ statements "not checked: the file declares no program"; admitted ]

let extractors directory =
  expect "both extractors" (run directory "extractor toy") ~exit_code:0
    [
      "\"letter\": \"X\", \"certificate\": \"certified\""; "\"letter\": \"Z\", \"certificate\": \"certified\"";
    ]

let wrong_requests directory =
  let refused ?(exit_code = 1) arguments message =
    expect arguments (run directory arguments) ~exit_code [ "lp_surgery"; message ]
  in
  refused "window nowhere" "no seed named nowhere";
  refused "window toy" "--products or --preset";
  refused "window toy --products Q0" "factor Q0";
  refused "window toy --products Z99" "label 99 of 26";
  refused "window toy --preset all-z --pivots 0" "1 pivot columns named for 2 rows";
  refused "star toy --products Z3" "product Z3";
  refused "star toy" "is required";
  refused "extractor toy --letter Y" "--letter Y";
  refused "certify toy" "FILE.qec is required";
  refused "other toy" "usage: " ~exit_code:2

let () =
  with_directory (fun directory ->
      written_windows directory;
      extractors directory;
      wrong_requests directory);
  print_endline "lp_surgery: windows written and read back, damaged files and wrong requests refused"
