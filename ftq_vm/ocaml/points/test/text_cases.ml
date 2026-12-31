(* The readers and writers of text that the tool has of its own: SHA-1, JSON, the patterns of a listing. *)

open Verdict_json
open Point_fixtures

let text_tests () =
  List.iter
    (fun (text, digest) ->
      expect_text
        ("sha1 of " ^ String.escaped (if String.length text > 20 then String.sub text 0 20 else text))
        ~want:digest (Point_names.sha1 text))
    [
      ("", "da39a3ee5e6b4b0d3255bfef95601890afd80709");
      ("abc", "a9993e364706816aba3e25717850c26c9cd0d89d");
      ("The quick brown fox jumps over the lazy dog", "2fd4e1c67a2d28fced849ee1bb76e7391b93eb12");
      ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", "84983e441c3bd26ebaae4aa1f95129e5e54670f1");
      (String.make 1_000_000 'a', "34aa973cd4c4daa4f61eeb2bdbad27316534016f");
    ];
  expect_text "md5 of nothing" ~want:"d41d8cd98f00b204e9800998ecf8427e" (Point_names.md5 "");
  expect_text "md5 of abc" ~want:"900150983cd24fb0d6963f7d28e17f72" (Point_names.md5 "abc");
  (* the JSON reader: what a strict reader takes and refuses *)
  List.iter
    (fun text ->
      expect ("JSON taken: " ^ text) (match parse_json text with _ -> true | exception Bad _ -> false))
    [
      "{}";
      " [1, -2, 3.5, 1e9, 2E-3, 0, -0] \n";
      {|{"a": {"b": [true, false, null]}}|};
      {|"\u00e9\ud83d\ude00\n\/\\\""|};
      "12345678901234567890123456789";
    ];
  List.iter
    (fun text ->
      expect ("JSON refused: " ^ text) (match parse_json text with _ -> false | exception Bad _ -> true))
    [
      "";
      "{";
      "[1,]";
      "{\"a\":1,}";
      "01";
      "1.";
      ".5";
      "+1";
      "1e";
      "NaN";
      "Infinity";
      "'a'";
      {|"\q"|};
      "\"a\nb\"";
      {|"\u12"|};
      {|"\u12g4"|};
      "{} x";
      "{\"a\" 1}";
      "tru";
      "\xef\xbb\xbf{}";
      {|"g\ud800"|};
      {|"\udc00g"|};
      {|"\ud800A"|};
      String.make 501 '[' ^ String.make 501 ']';
    ];
  expect "JSON: nested as deep as the reader goes"
    (match parse_json (String.make 500 '[' ^ String.make 500 ']') with Arr _ -> true | _ -> false);
  expect "JSON: an escape is the character"
    (parse_json {|"\u00e9\ud83d\ude00"|} = Str "\xc3\xa9\xf0\x9f\x98\x80");
  expect "JSON: an object of many fields is read in the time of its size"
    (let fields =
       List.init 200_000 (fun i -> (Printf.sprintf "k%d" (i mod 150_000), Num (string_of_int i)))
     in
     let read = Point_json.fields_of fields in
     List.length read = 150_000
     && List.hd read = ("k0", Num "150000")
     && Point_json.json_equal (Obj fields) (Obj (List.rev read)));
  expect "what a marker's field says"
    (List.for_all
       (fun j -> Point_json.truthy (Some j))
       [ Bool true; Num "1"; Num "-0.5"; Str "false"; Arr [ Null ]; Obj [ ("a", Null) ] ]
    && not
         (List.exists Point_json.truthy
            [
              None;
              Some Null;
              Some (Bool false);
              Some (Num "0");
              Some (Num "-0.0");
              Some (Num "0e7");
              Some (Str "");
              Some (Arr []);
              Some (Obj []);
            ]));
  expect "JSON: a repeated key has its last value"
    (Point_json.get (match parse_json {|{"a": 1, "b": 2, "a": 3}|} with Obj f -> f | _ -> []) "a"
    = Some (Num "3"));
  expect "JSON: 1 and 1.0 are different figures"
    (Point_json.whole (Num "1") = Some (false, "1")
    && Point_json.whole (Num "1.0") = None
    && Point_json.whole (Bool true) = None);
  expect "JSON: -0 is 0, 007 is 7"
    (Point_json.whole (Num "-0") = Some (false, "0")
    && Point_text.natural "007" = "7"
    && Point_text.natural "000" = "0");
  List.iter
    (fun (x, y) -> expect (Printf.sprintf "one value: %s and %s" x y) (Point_json.number_equal x y))
    [
      ("4", "4.0");
      ("4", "40e-1");
      ("4", "0.4E+1");
      ("400", "4e2");
      ("0", "-0.0");
      ("0", "0e5");
      ("-1.50", "-15e-1");
      ("12345678901234567890", "12345678901234567890.0");
    ];
  List.iter
    (fun (x, y) -> expect (Printf.sprintf "two values: %s and %s" x y) (not (Point_json.number_equal x y)))
    [
      ("4", "4.5");
      ("4", "-4");
      ("4", "40");
      ("4", "4.00000000000000000001");
      ("1e400", "1e401");
      ("4", "4e9999999999");
    ];
  expect "numbers of any size compare"
    (Point_text.natural_compare "100000000000000000000000000000" "99999999999999999999" > 0
    && Point_text.natural_compare "9" "10" < 0);
  expect_text "JSON on one line" ~want:{|{"a": [1, "x\n\u00e9", null, true], "b": {}}|}
    (Point_json.json_line (Obj [ ("a", Arr [ Num "1"; Str "x\n\xc3\xa9"; Null; Bool true ]); ("b", Obj []) ]));
  expect_text "JSON over lines"
    ~want:"{\n  \"a\": [\n    1,\n    \"x\"\n  ],\n  \"b\": [],\n  \"c\": {\n    \"d\": null\n  }\n}"
    (Point_json.json_lines 0
       (Obj [ ("a", Arr [ Num "1"; Str "x" ]); ("b", Arr []); ("c", Obj [ ("d", Null) ]) ]));
  expect_text "a list in a message" ~want:"['a', \"it's\", 'b\\\\c']"
    (Point_text.quoted_list [ "a"; "it's"; "b\\c" ]);
  (* a machine block *)
  expect "machine fields"
    (Machine_block.machine_fields
       "machine { qubits: 16 total, rate: 007 bits/us,gate_ns:5ns }\nspec factory:\n"
    = [ ("qubits", ("16", "total")); ("rate", ("7", "bits/us")); ("gate_ns", ("5", "ns")) ]);
  expect "a machine field without a unit reads its last digit as the unit"
    (Machine_block.machine_field " qubits: 16 " = Some ("qubits", ("1", "6")));
  List.iter
    (fun field -> expect ("no machine field: " ^ field) (Machine_block.machine_field field = None))
    [
      "qubits: 5";
      "qubits 5 total";
      "qubits: total";
      "qubits: 5 total extra";
      "5: 5 total";
      "";
      "qubits: -5 total";
    ];
  List.iter
    (fun text ->
      expect
        ("no machine block: " ^ String.escaped text)
        (match Machine_block.machine_fields text with
        | _ -> false
        | exception Machine_block.Not_a_machine _ -> true))
    [
      "program:\n";
      "machine {\n qubits: 1 total }\n";
      "machine { qubits: 1 total, qubits: 2 total }\n";
      "machine { qubits: 1 }\n";
    ];
  expect "the same machine, its fields in another order and its blanks moved"
    (Machine_block.machine_identity "machine { a: 1 x, b: 02 y }\nspec factory:\n  resource { q: 1 total }\n"
    = Machine_block.machine_identity
        "machine {b: 2 y,   a: 1 x}\nspec factory:\n\tresource { q: 1 total }\n\n");
  expect "another machine"
    (Machine_block.machine_identity "machine { a: 1 x }\n"
    <> Machine_block.machine_identity "machine { a: 2 x }\n");
  expect "another factory contract is another machine"
    (Machine_block.machine_identity "machine { a: 1 x }\nspec factory:\n  resource { q: 1 total }\n"
    <> Machine_block.machine_identity "machine { a: 1 x }\nspec factory:\n  resource { q: 2 total }\n");
  expect "a machine that does not parse is its bytes"
    (Machine_block.machine_identity "machine { a }\n" <> Machine_block.machine_identity "machine { a }\n\n");
  (* calls *)
  expect_lines "the names called"
    ~want:[ "g"; "h"; "k"; "uncompute"; "call" ]
    (Listing_facts.call_names
       "  @0 ns  call g(0)\n\
       \  call uncompute h[1]\n\
       \  recall x(0)\n\
       \  x.call y(0)\n\
       \  call\n\
       \    k: 1\n\
       \  call uncompute(2)\n\
       \  call uncompute\n\
       \  call  m, call(n)\n\
       \  f'call z(0)\n");
  expect_lines "the round call of a maintenance contract" ~want:[ "round"; "other" ]
    (Listing_facts.round_bodies
       "spec maintenance:\n\
       \  round_body round(0)\n\
        round_body none\n\
        \tround_body  other\n\
       \  round_bodyx z\n\
       \  round_body\n");
  expect "a spec's fields"
    (Listing_facts.spec_fields
       "spec g:\n  requires x\n  resource { qubits: 1 total, window: f(1, 2) .. 3 ns, bare }\n"
    = Some [ ("qubits", "1 total"); ("window", "f(1, 2) .. 3 ns"); ("bare", "") ]);
  expect "a spec without a closed block"
    (Listing_facts.spec_fields "spec g:\n  resource { qubits: 1 total\n" = None
    && Listing_facts.spec_fields "spec g:\nresource { }\n" = None);
  List.iter
    (fun value -> expect ("a literal: " ^ value) (Listing_facts.is_literal value))
    [ "1 total"; "100   ns"; "0 bits/us" ];
  List.iter
    (fun value -> expect ("no literal: " ^ value) (not (Listing_facts.is_literal value)))
    [ "1"; "n total"; "1 total extra"; "1total"; ""; " 1 total" ];
  List.iter
    (fun value -> expect ("a window: " ^ value) (Listing_facts.is_window value))
    [ "0 .. 100 ns"; "0..100 ns"; "5 ..7   ns" ];
  List.iter
    (fun value -> expect ("no window: " ^ value) (not (Listing_facts.is_window value)))
    [ "0 .. 100"; "0 . 100 ns"; "0 .. n ns"; "0 .. 100ns"; "0 .. 100 ns x"; ".. 1 ns" ];
  (* paths *)
  expect "the paper of a path"
    (match Point_paths.paper_folder (root // "A" // "Resource" // "X" // "Resource" // "p") with
    | Some paper -> Point_paths.same_path paper (root // "A" // "Resource" // "X")
    | None -> false);
  expect "a path in no paper" (Point_paths.paper_folder (root // "A" // "Sensitivity" // "p") = None);
  expect "the step Resource in the letter case the system reads"
    (Point_paths.paper_folder (root // "A" // "resource" // "p") <> None = Sys.win32);
  expect "a stage name"
    (Point_paths.stage_extension "a/b/X.sysprog" = Some ".sysprog"
    && Point_paths.stage_extension "a/.sysprog" = None
    && Point_paths.stage_extension "a/X.machine" = None);
  expect "a stage name is in lower case on every system"
    (Point_paths.stage_extension "a/X.SYSPROG" = None && Point_paths.stage_extension "X.Qec" = None);
  expect_lines "a path as written, without its idle steps"
    ~want:[ "a/b/c"; "/a/b"; "."; "a/../b"; "x" ]
    (List.map Point_paths.plain [ "a/./b//c/"; "/a/b/."; "./"; "a/../b/"; "./x" ]);
  expect "below"
    (Point_paths.below (root // "a" // "b") ~above:root = Some [ "a"; "b" ]
    && Point_paths.below root ~above:root = None
    && Point_paths.below root ~above:(root // "a") = None);
  (* removing a folder removes a link in it, not what the link leads to *)
  let outside = root // "scratch" // "linked" and holder = root // "scratch" // "holder" in
  put (outside // "kept.txt") "kept";
  put (holder // "own.txt") "own";
  Unix.chmod (holder // "own.txt") 0o444;
  link ~target:outside (holder // "link");
  expect "a link is a link, a folder is none"
    (Point_paths.is_link (holder // "link")
    && (not (Point_paths.is_link holder))
    && not (Point_paths.is_link (root // "scratch" // "nothing")));
  expect "a link itself is not removed as a folder"
    (Folder_moves.remove_folder (holder // "link") <> None && Sys.file_exists (holder // "link" // "kept.txt"));
  expect "a folder is removed, a read-only file and a link in it included"
    (Folder_moves.remove_folder holder = None && not (Sys.file_exists holder));
  expect "what a removed link led to is kept" (read (outside // "kept.txt") = "kept");
  expect "nothing to remove"
    (Folder_moves.remove_folder holder = None && Folder_moves.remove_folder (outside // "kept.txt") <> None);
  expect "the paths the VM's JSON may not hold"
    (List.for_all Verdict_facts.local_path [ "/x"; "\\x"; "C:\\x"; "c:/x" ]
    && not (List.exists Verdict_facts.local_path [ "x/y"; "T.sysprog"; "C:x"; ""; "1:/x" ]));
  expect_text "local paths taken out of the VM's text, every other byte kept"
    ~want:
      "{\"source\":\"T.sysprog\" ,\n\
      \ \"a\":[\"m.machine\",\"x/y\",\"c.sysprog\"],\"m.machine\":1, \"b\":\"C:x\",\"n\":1.50}"
    (Verdict_facts.without_local_paths
       "{\"source\":\"D:\\\\w\\\\c.sysprog\" ,\n\
       \ \"a\":[\"/w/m.machine\",\"x/y\",\"D:\\\\w\\\\c.sysprog\"],\"/k/m.machine/\":1, \
        \"b\":\"C:x\",\"n\":1.50}"
       "T.sysprog");
  expect_text "what is no JSON object is left as it is" ~want:"[\"/x\"]"
    (Verdict_facts.without_local_paths "[\"/x\"]" "T.sysprog");
  (* the index of the points *)
  let readme = root // "scratch" // "README.md" in
  put readme
    "# Points\n\n\
     | a | b |\n\
     |---|---|\n\
     | 1 | 2 |\n\n\
     text\n\n\
    \  | Point | machine | Verdict |\n\
    \  |:--|---|--:|\n\
    \  | `Q20` | 20 qubits | `RESOURCE_VALIDATED` |\r\n\
     | Q3 | 3 qubits | REFUSED |\n\
     | short | row |\n\
     |  | empty first cell | x |\n\
     | Q20 | again | ERROR CAPACITY |\n\n\
     | point | verdict |\n\
     | later | table |\n";
  expect "the index of the points"
    (Point_neighbours.index_verdicts readme = [ ("Q20", "ERROR CAPACITY"); ("Q3", "REFUSED") ]);
  expect "no index" (Point_neighbours.index_verdicts (root // "scratch" // "none.md") = []);
  (* the listing's facts *)
  let errors, facts = Listing_facts.listing_facts (listing "20") 2 in
  expect_lines "the base listing has no defect" ~want:[] errors;
  expect "the base listing's gadgets"
    (facts.Listing_facts.gadgets = [ "g"; "idle" ]
    && facts.Listing_facts.with_spec = [ "g" ]
    && facts.Listing_facts.without_spec = [ "idle" ]
    && facts.Listing_facts.called = [ "g" ]);
  let errors, facts =
    Listing_facts.listing_facts
      (machine_text "20" ^ "spec maintenance:\n  round_body round\n  resource { qubits: 1 total }\n"
     ^ spec_of "round" ^ gadget "round" ^ spec_of "g"
      ^ Printf.sprintf "gadget g%s(q) spans 100 ns:\n  @0 ns  call uncompute inner(q)\n" registers
      ^ gadget "inner" ^ spec_program ^ program)
      2
  in
  expect_lines "a maintenance contract's round and a chain of calls reach gadgets" ~want:[] errors;
  expect "reached through round_body and through a call in a gadget"
    (facts.Listing_facts.called = [ "g"; "inner"; "round" ] && facts.Listing_facts.without_spec = [ "inner" ]);
  let errors, _ =
    Listing_facts.listing_facts
      (machine_text "20" ^ spec_of "g"
      ^ Printf.sprintf "gadget g%s(q) spans 100 ns:\n  @0 ns  call <program>(q)\n" registers
      ^ spec_program ^ program)
      2
  in
  expect_lines "a call of a name that is no gadget, with the chain that reaches it"
    ~want:[ "call of <program>, which is no gadget of the listing (<program> <- g <- <program>)" ]
    errors

let () = test_main text_tests
