open Formalrv_compile
open Gexpr

let require label condition = if not condition then failwith ("call export capture: " ^ label)

let rec selectors = function
  | Qec_ast.Stmt (CondFrame ([ SelBits (CRec, band, _) ], _)) -> [ band ]
  | Seq (a, b) -> selectors a @ selectors b
  | ForRange (_, _, _, body) | Guard (_, body) -> selectors body
  | _ -> []

let check_selector file binder lo hi prefix count chosen =
  let result = Rules1.compile (Code.of_name "surface" 3) file in
  require "no gadget refusals" (result.refusals = []);
  let band =
    match selectors result.file.body with
    | [ band ] -> band
    | _ -> failwith "call export capture: expected one retained conditional frame"
  in
  let pitch = (((hi - 1) * prefix) + count) * 6 in
  for value = lo to hi - 1 do
    let env name = if name = binder then value else 0 in
    let expected = ((value - lo) * pitch) + (((value * prefix) + chosen) * 6) + 4 in
    require
      (Printf.sprintf "%s=%d expected [%d,%d)" binder value expected (expected + 2))
      (idx_eval env band.lo = expected && idx_eval env band.hi = expected + 2)
  done

let generated style lo hi prefix count chosen =
  let binder = if style = 2 then "k" else "i" in
  let pre bound indent =
    Printf.sprintf "%sfor 0 <= j < %s*%d:\n%s  measure Z data[0] -> m[j]\n" indent bound prefix indent
  in
  let callee = Printf.sprintf "  for 0 <= i < %d:\n    measure Z data[0] -> c[i]\n" count in
  let definitions, body =
    if style = 1 then ("gadget fill():\n" ^ callee, pre binder "    " ^ "    fill()\n")
    else
      let wrapper = if style = 3 then "\ngadget wrapper(a):\n  fill(a)\n" else "" in
      ( "gadget fill(b):\n" ^ pre "b" "  " ^ callee ^ wrapper,
        Printf.sprintf "    %s(%s)\n" (if style = 3 then "wrapper" else "fill") binder )
  in
  let text =
    Printf.sprintf
      "code surface d=3\n\
       %s\n\
       program[q: 1, c: %d]:\n\
      \  for %d <= %s < %d:\n\
       %s    when c[%d]:\n\
      \      frame X data[0]\n"
      definitions
      (max count (hi * prefix))
      lo binder hi body chosen
  in
  (binder, Qppm_parse.parse_file text)

let () =
  let source = Qppm_parse.parse_file (Artifact_io.read_file Sys.argv.(1)) in
  check_selector source "i" 0 2 1 2 0;
  let cases = ref 0 in
  for style = 0 to 3 do
    for lo = 0 to 2 do
      for trips = 1 to 3 do
        for prefix = 0 to 3 do
          for count = 1 to 4 do
            for chosen = 0 to count - 1 do
              let hi = lo + trips in
              let binder, file = generated style lo hi prefix count chosen in
              check_selector file binder lo hi prefix count chosen;
              incr cases
            done
          done
        done
      done
    done
  done;
  let entry : Lowering_context.cexport =
    {
      esrc = Var "i";
      esrc_reg = Qppm_ast.C;
      emaybe_written = false;
      eopaque = false;
      eunsupported_escape = None;
      ebnd = Some ("i", Var "i", Lit 5);
      eband = { lo = Add (Var "rv_export0", Var "i"); hi = Add (Var "i", Lit 2) };
      edepth = 2;
    }
  in
  let actuals = [ ("b", Var "i"); ("rv_export1", Lit 7) ] in
  let renamed = Record_exports.protect_export_binder actuals (Var "rv_export2") entry in
  require "freshness includes template, actuals, formal keys and caller base"
    (renamed.ebnd = Some ("rv_export3", Var "i", Lit 5));
  require "rename only the bound occurrences"
    (renamed.esrc = Var "rv_export3" && renamed.eband.lo = Add (Var "rv_export0", Var "rv_export3"));
  require "noncapturing exports retain their syntax"
    (Record_exports.protect_export_binder [] (Lit 0) entry = entry);
  Printf.printf "call export capture: actual regression, %d placements and fresh-binder controls passed\n"
    !cases
