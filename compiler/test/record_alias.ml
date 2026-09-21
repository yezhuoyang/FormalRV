open Formalrv_compile

let compile text = Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file text)
let rejected name text =
  match compile text with
  | _ -> failwith ("record lookup silently accepted a possible newer writer: " ^ name)
  | exception Rules1.Refuse1 reason ->
      if not (String.starts_with
        ~prefix:"program body: source outcome c[i] may alias a newer write" reason)
      then failwith ("unexpected refusal in " ^ name ^ ": " ^ reason)

let program newer reg = Printf.sprintf
  "params i, j\ncode surface d=1\nprogram[q: 1, c: i+j+2]:\n\
   \x20 measure Z data[0] -> c[i]\n\
   \x20 measure Z data[0] -> %s[%s]\n\
   \x20 when c[i]:\n\x20   frame X data[0]\n" reg newer

let rec selectors = function
  | Qec_ast.Stmt (CondFrame ([SelBits (CRec, band, _)], _)) -> [band]
  | Seq (a, b) -> selectors a @ selectors b
  | ForRange (_, _, _, body) | Guard (_, body) -> selectors body
  | _ -> []

let selects name lo hi text =
  match selectors (compile text).file.body with
  | [band] when Gexpr.fold band.lo = Lit lo && Gexpr.fold band.hi = Lit hi -> ()
  | _ -> failwith ("record lookup selected the wrong writer: " ^ name)

let () =
  let text = Artifact_io.read_file "fixtures/translation/RecordAlias.qppm" in
  rejected "actual two-write counterexample" text;
  rejected "ordinary symbolic alias" (program "j" "c");
  rejected "saturating subtraction aliases at zero" (program "i-1" "c");
  selects "exact newest writer" 2 4 (program "i" "c");
  selects "pointwise separated newer writer" 0 2 (program "i+1" "c");
  selects "separate source register" 0 2 (program "j" "m");
  rejected "callee return aliases an earlier local write"
    "params i, j\ncode surface d=1\ngadget write(j):\n  measure Z data[0] -> c[j]\nprogram[q: 1, c: i+j+1]:\n  measure Z data[0] -> c[i]\n  write(j)\n  when c[i]:\n    frame X data[0]\n";
  rejected "guarded newer alias requires old-value selection"
    "params i, j\ncode surface d=1\nprogram[q: 1, c: i+j+1]:\n  measure Z data[0] -> c[i]\n  when c[i]:\n    measure Z data[0] -> c[j]\n  when c[i]:\n    frame X data[0]\n";
  selects "empty loop preserves earlier writer" 0 2
    "params i, j\ncode surface d=1\nprogram[q: 1, c: i+j+1]:\n  measure Z data[0] -> c[i]\n  for 0 <= k < 0:\n    measure Z data[0] -> c[j]\n  when c[i]:\n    frame X data[0]\n";
  ignore (compile
    "params n\ncode surface d=1\nprogram[q: 1, c: n+1]:\n  for 0 <= i < n:\n    measure Z data[0] -> c[i]\n    measure Z data[0] -> c[i+1]\n    when c[i]:\n      frame X data[0]\n");
  print_endline "record aliases: 10 alias, call, guard, empty-loop and separation controls passed"
