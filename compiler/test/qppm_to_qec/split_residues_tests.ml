(* Specialisation by residue (Split_residues, `--opt split-residues`): the rewritten program has the same trace as
   the source at every parameter value (Statements), the choice by residue becomes a
   literal in the copies, the loop is unrolled in order, and a program without such a choice is unchanged. *)
open Formalrv_compile

let run params = Statements.run ~params

open Qppm_ast

let parse = Qppm_parse.parse_file

let check label value =
  if not value then (
    Printf.printf "FAIL split residues: %s\n" label;
    exit 1)

let rec mentions_mod = function
  | Gexpr.Mod _ -> true
  | Gexpr.Lit _ | Gexpr.Var _ -> false
  | Gexpr.Add (a, b) | Gexpr.Sub (a, b) | Gexpr.Mul (a, b) | Gexpr.Pow (a, b) | Gexpr.Div (a, b) ->
      mentions_mod a || mentions_mod b
  | Gexpr.Arr (_, a) | Gexpr.TableMax (_, a) -> mentions_mod a
  | Gexpr.IfLt (a, b, c, d) -> mentions_mod a || mentions_mod b || mentions_mod c || mentions_mod d
  | Gexpr.RecBand (a, b, c) -> mentions_mod a || mentions_mod b || mentions_mod c
  | Gexpr.Sum (_, n, b) -> mentions_mod n || mentions_mod b

let body_has_mod (b : ast) =
  let found = ref false in
  ignore
    (map_exprs
       (fun e ->
         if mentions_mod e then found := true;
         e)
       b);
  !found

let () =
  (* CainXu's shape: the register is chosen by (m + pass) mod 2, two calls below the loop over m *)
  let text =
    String.concat "\n"
      [
        "params n";
        "gadget leaf(b):";
        "  frame X data[b]";
        "gadget choose(m, pass):";
        "  leaf(1 + 2*((m + pass) mod 2))";
        "  leaf(m)";
        "gadget layer(m):";
        "  choose(m, 0)";
        "  choose(m, 1)";
        "program[q: n + 8, c: 1]:";
        "  for 0 <= m < n:";
        "    layer(m)";
        "";
      ]
  in
  let source = parse text in
  let rewritten, log = Split_residues.apply source in
  List.iter (fun l -> Printf.printf "  %s\n" l) log;
  for n = 0 to 7 do
    check (Printf.sprintf "same trace at n = %d" n) (run [ ("n", n) ] source = run [ ("n", n) ] rewritten)
  done;
  let names = List.map (fun g -> g.gname) rewritten.gadgets in
  let copies = List.filter (fun n -> String.length n > 8 && String.sub n 0 8 = "choose__") names in
  check "four copies of the choosing gadget (m parity x pass)" (List.length copies >= 4);
  let contains s sub =
    let n = String.length sub in
    let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
    go 0
  in
  let both = List.filter (fun n -> contains n "m_r" && contains n "pass_v") copies in
  check "copies with both facts exist" (List.length both = 4);
  List.iter
    (fun n ->
      match find_gadget rewritten n with
      | Some g -> check (n ^ ": the choice is a literal (no mod left)") (not (body_has_mod g.gbody))
      | None -> check (n ^ " missing") false)
    both;
  check "the loop over m is unrolled (log)"
    (List.exists (fun l -> String.length l > 8 && String.sub l 0 8 = "loop ove") log);
  (* the call closure after the copies: `choose` is called at two literals, so each call goes to a copy and the
     original is reached by no call; `leaf` is called by the copies; `spare` was never named by a call *)
  let closed =
    parse
      (String.concat "\n"
         [
           "gadget leaf(b):";
           "  frame X data[b]";
           "gadget spare(b):";
           "  frame Z data[b]";
           "gadget choose(m):";
           "  leaf(m mod 2)";
           "program[q: 4, c: 1]:";
           "  choose(0)";
           "  choose(1)";
           "";
         ])
  in
  let copied, _ = Split_residues.apply closed in
  let kept, dropped = Split_residues.close_after ~before:closed copied in
  let kept_names = List.map (fun g -> g.gname) kept.gadgets in
  check "after the copies, the original every call of which goes to a copy is left out"
    (dropped = [ "choose" ]);
  check "its copies, their callee and a gadget no call ever named stay"
    (List.mem "leaf" kept_names && List.mem "spare" kept_names
    && (not (List.mem "choose" kept_names))
    && List.length (List.filter (fun n -> String.length n > 8 && String.sub n 0 8 = "choose__") kept_names)
       = 2);
  check "the closed program runs as the source" (run [] closed = run [] kept);
  (* a gadget no call names stays, and so does what it calls: `orphan` calls `choose`, every other call of which
     goes to a copy *)
  let orphaned =
    parse
      (String.concat "\n"
         [
           "gadget leaf(b):";
           "  frame X data[b]";
           "gadget choose(m):";
           "  leaf(m mod 2)";
           "gadget orphan(m):";
           "  choose(m)";
           "program[q: 4, c: 1]:";
           "  choose(0)";
           "  choose(1)";
           "";
         ])
  in
  let copied, _ = Split_residues.apply orphaned in
  let kept, dropped = Split_residues.close_after ~before:orphaned copied in
  let kept_names = List.map (fun g -> g.gname) kept.gadgets in
  check "a gadget no call names keeps the gadget it calls"
    (dropped = [] && List.mem "orphan" kept_names && List.mem "choose" kept_names);
  let closed_first, _ = Split_residues.close_after ~before:source rewritten in
  for n = 0 to 7 do
    check
      (Printf.sprintf "the first program, closed after its copies: same trace at n = %d" n)
      (run [ ("n", n) ] source = run [ ("n", n) ] closed_first)
  done;
  (* a descending index (the GCD's groups read back from the last, `nG - (j + 1)`): in the loop unrolled by 2
     the difference never truncates, so its residue is decided; the tail trip is a literal *)
  let descending =
    parse
      (String.concat "\n"
         [
           "gadget leaf(b):";
           "  frame X data[b]";
           "gadget choose(m):";
           "  leaf(m mod 2)";
           "program[q: 4, c: 1]:";
           "  for 1 <= j < 8:";
           "    choose(9 - (j + 1))";
           "";
         ])
  in
  let dsplit, dlog = Split_residues.apply descending in
  check "descending index: the loop is unrolled by 2"
    (List.exists (fun l -> contains l "unrolled by 2 in order") dlog);
  check "descending index: same trace" (run [] descending = run [] dsplit);
  check "descending index: every call goes to a copy (a residue or, in the tail, a literal)"
    (let cs = Split_residues.calls (Option.get dsplit.prog_body) in
     cs <> []
     && List.for_all (fun (name, _) -> name <> "choose") cs
     && List.exists (fun (name, _) -> contains name "m_v") cs
     && List.exists (fun (name, _) -> contains name "m_r") cs);
  (* a formal chosen on by two moduli (the GCD's group index: j mod 2 for the flag store, j mod 3 beside it):
     the loop is unrolled by their least common multiple, so each copy decides both *)
  let two_moduli =
    parse
      (String.concat "\n"
         [
           "gadget leaf(b):";
           "  frame X data[b]";
           "gadget choose(m):";
           "  leaf(m mod 2)";
           "  leaf(2 + m mod 3)";
           "program[q: 8, c: 1]:";
           "  for 0 <= j < 13:";
           "    choose(j)";
           "";
         ])
  in
  let msplit, mlog = Split_residues.apply two_moduli in
  check "two moduli: the loop is unrolled by 6"
    (List.exists (fun l -> contains l "unrolled by 6 in order") mlog);
  check "two moduli: same trace" (run [] two_moduli = run [] msplit);
  check "two moduli: every copy's choices are literals"
    (List.for_all (fun g -> (not (contains g.gname "choose__")) || not (body_has_mod g.gbody)) msplit.gadgets
    && List.exists (fun g -> contains g.gname "choose__") msplit.gadgets);
  (* a program without a choice by residue on a formal comes back unchanged *)
  let plain =
    parse
      "params n\n\
       gadget leaf(b):\n\
      \  frame X data[b]\n\
       program[q: n + 2, c: 1]:\n\
      \  for 0 <= m < n:\n\
      \    leaf(m)\n"
  in
  let same, log2 = Split_residues.apply plain in
  check "no choice by residue: unchanged" (same == plain && log2 = []);
  (* a residue the call site cannot decide (an argument of unknown parity) leaves the call alone *)
  let undecided =
    parse
      "params n, x\n\
       gadget leaf(b):\n\
      \  frame X data[b]\n\
       gadget choose(m):\n\
      \  leaf(m mod 2)\n\
       program[q: n + 2, c: 1]:\n\
      \  choose(x)\n"
  in
  let kept, _ = Split_residues.apply undecided in
  for x = 0 to 3 do
    check "undecided residue: same trace"
      (run [ ("n", 1); ("x", x) ] undecided = run [ ("n", 1); ("x", x) ] kept)
  done;
  check "undecided residue: the call keeps the source gadget"
    (match kept.prog_body with Some (Call ("choose", _, _)) -> true | _ -> false);
  (* Beverland's bvRecycled shape: a loop split by residue whose body holds conditional widths and addresses
     (`if 2 < t - m then 2 else t - m`), which the index-only substitution refuses; the copies substitute
     through the conditional *)
  let conditional =
    parse
      (String.concat "\n"
         [
           "params n, t";
           "gadget leaf(b):";
           "  frame X data[b]";
           "gadget choose(m):";
           "  leaf(m mod 2)";
           "gadget wide(w):";
           "  for 0 <= i < w:";
           "    frame Z data[4 + i]";
           "program[q: 8, c: 1]:";
           "  for 0 <= m < n:";
           "    choose(m)";
           "    frame X data[(if 2 < t - m then 2 else t - m)]";
           "    wide((if 2 < t - m then 2 else t - m))";
           "";
         ])
  in
  let split, log3 = Split_residues.apply conditional in
  check "conditional body: the loop is split by residue"
    (List.exists (fun l -> contains l "unrolled by 2 in order") log3);
  for n = 0 to 5 do
    for t = 0 to 4 do
      check
        (Printf.sprintf "conditional body: same trace at n = %d, t = %d" n t)
        (run [ ("n", n); ("t", t) ] conditional = run [ ("n", n); ("t", t) ] split)
    done
  done;
  (* `literal-choices`: an unrolled loop whose trips choose a call by their index (an adder's first cell and its
     interior cells) makes no copy for the call no trip makes; without the option the copy at i = 0 is made *)
  let choice_options =
    [ Optional_passes.clone_by_value; Optional_passes.literal_choices; Optional_passes.pair_levels ]
  in
  let choice_saved = List.map (fun (o : Optional_passes.t) -> (o, !(o.cell))) choice_options in
  Fun.protect
    ~finally:(fun () -> List.iter (fun ((o : Optional_passes.t), v) -> o.cell := v) choice_saved)
    (fun () ->
      List.iter (fun (o : Optional_passes.t) -> o.cell := false) choice_options;
      Optional_passes.clone_by_value.cell := true;
      let cells =
        parse
          (String.concat "\n"
             [
               "gadget first():";
               "  frame X data[0]";
               "gadget interior(i):";
               "  frame Z data[i]";
               "  frame X data[i + 1]";
               "gadget cells():";
               "  for 0 <= i < 3:";
               "    if i != 0:";
               "      interior(i) @ id()";
               "    else:";
               "      first() @ id()";
               "program[q: 8, c: 1]:";
               "  cells() @ id()";
               "";
             ])
      in
      let copies_of f =
        List.filter (fun n -> contains n "interior__") (List.map (fun g -> g.gname) f.gadgets)
      in
      let kept, _ = Split_residues.apply cells in
      check "without literal-choices the call no trip makes has its copy"
        (List.exists (fun n -> contains n "i_v0") (copies_of kept));
      Optional_passes.literal_choices.cell := true;
      let decided, _ = Split_residues.apply cells in
      check "literal-choices: a copy for each trip that calls the interior cell, none at i = 0"
        (List.length (copies_of decided) = 2
        && not (List.exists (fun n -> contains n "i_v0") (copies_of decided)));
      check "literal-choices: the copies leave no choice in the unrolled body"
        (match find_gadget decided "cells" with
        | Some g ->
            let rec plain = function Ite _ -> false | App (a, b) -> plain a && plain b | _ -> true in
            plain g.gbody
        | None -> false);
      check "literal-choices: same trace as the source"
        (run [] decided = run [] cells && run [] kept = run [] cells));
  (* Negative record guards are structural: discover their addresses/calls and
     specialize the guarded body without reversing or consuming the condition. *)
  let options =
    [ Optional_passes.clone_by_value; Optional_passes.window_copies; Optional_passes.split_residues ]
  in
  let saved = List.map (fun (o : Optional_passes.t) -> (o, !(o.cell))) options in
  Fun.protect
    ~finally:(fun () -> List.iter (fun (o, value) -> o.Optional_passes.cell := value) saved)
    (fun () ->
      let open Gexpr in
      List.iter (fun (o : Optional_passes.t) -> o.cell := false) options;
      Optional_passes.clone_by_value.cell := true;
      let helpers =
        String.concat "\n"
          [
            "params n, base";
            "gadget leaf(a):";
            "  when !c[a mod 2]:";
            "    frame X data[a]";
            "gadget span(width, b):";
            "  when !c[0]:";
            "    for 0 <= i < width:";
            "      leaf(b+i) @ id()";
            "";
          ]
      in
      let guarded =
        parse
          (helpers
          ^ String.concat "\n"
              [
                "program[q: 8, c: 2]:";
                "  measure Z data[0] -> c[0]";
                "  measure Z data[1] -> c[1]";
                "  span(2, 2) @ id()";
                "";
              ])
      in
      let rel = Split_residues.relevance guarded in
      List.iter
        (fun (g, p) ->
          check
            ("negative guard address/bound relevance " ^ g ^ "." ^ p)
            (List.mem 0 (List.assoc p (Hashtbl.find rel g))))
        [ ("leaf", "a"); ("span", "b"); ("span", "width") ];
      let rewritten, _ = Split_residues.apply guarded in
      check "negative guards read the same records"
        (run [ ("n", 2); ("base", 2) ] guarded = run [ ("n", 2); ("base", 2) ] rewritten);
      let span =
        match Split_residues.calls (Option.get rewritten.prog_body) with
        | [ (name, [ Lit 2; Lit 2 ]) ] when name <> "span" -> Option.get (find_gadget rewritten name)
        | _ ->
            check "negative-guard caller specializes" false;
            Option.get (find_gadget rewritten "span")
      in
      check "negative outer guard survives loop specialization"
        (match span.gbody with CondNot ({ creg = C; cidx = Lit 0 }, _) -> true | _ -> false);
      let leaves = Split_residues.calls span.gbody in
      check "negative guard retains two ordered nested calls" (List.length leaves = 2);
      List.iter2
        (fun (name, args) wire ->
          check "nested negative-guard leaf specializes in order" (name <> "leaf" && args = [ Lit wire ]);
          check "specialized guard keeps negative polarity and its mapped record index"
            (match (Option.get (find_gadget rewritten name)).gbody with
            | CondNot ({ creg = C; cidx = Lit record }, FrameP [ f ]) ->
                record = wire mod 2 && f.reg = Q && f.kind = X && f.qubit = Lit wire && f.sel = None
            | _ -> false))
        leaves [ 2; 3 ];
      let local =
        parse
          (String.concat "\n"
             [
               "params n, base";
               "gadget localLeaf(a):";
               "  when !c[0]:";
               "    frame X data[a]";
               "gadget localSpan(width, b):";
               "  when !c[0]:";
               "    for 0 <= i < width:";
               "      localLeaf(b+i) @ id()";
               "program[q: n+4, c: 2]:";
               "  for 0 <= base < n:";
               "    when !c[0]:";
               "      localSpan(base, base) @ id()";
               "";
             ])
      in
      let local, _ = Split_residues.apply local in
      check "negative guards do not turn a caller-local bound into a global clone fact"
        (match local.prog_body with
        | Some
            (ForRange
               ( v,
                 Lit 0,
                 Var "n",
                 CondNot ({ creg = C; cidx = Lit 0 }, Call ("localSpan", [ Var a; Var b ], MapId)) )) ->
            v = a && a = b
        | _ -> false);
      let window =
        Option.get
          (find_gadget
             (parse
                "gadget window(k,b):\n\
                \  for 0 <= i < k:\n\
                \    when !c[0]:\n\
                \      measure X data[b+i] Z anc[0] -> c[1]\n")
             "window")
      in
      let positive =
        match window.gbody with
        | ForRange (v, lo, hi, CondNot (c, b)) -> ForRange (v, lo, hi, Cond (c, b))
        | _ ->
            check "negative window fixture" false;
            Nop
      in
      let sites = Split_residues.window_sites window.gbody in
      check "negative guards preserve window candidates, addresses and enclosing bounds"
        (sites = Split_residues.window_sites positive
        && List.mem (Var "k") sites
        && List.mem (Add (Var "b", Var "i")) sites));
  (* window copies: a short descending loop whose variable reaches a window's address is unrolled in its own
     order, so each level gets its literal copy (the carry tree's levels on the way down) *)
  let wopts = [ Optional_passes.window_copies; Optional_passes.lp_windows ] in
  let wsaved = List.map (fun (o : Optional_passes.t) -> (o, !(o.cell))) wopts in
  Fun.protect
    ~finally:(fun () ->
      List.iter (fun ((o : Optional_passes.t), v) -> o.cell := v) wsaved;
      Split_residues.point := [];
      Split_residues.orbits := None;
      Split_residues.pins := [])
    (fun () ->
      List.iter (fun (o : Optional_passes.t) -> o.cell := true) wopts;
      Split_residues.point := [ ("n", 1) ];
      Split_residues.orbits := Some { Surgery_windows.k = 36; ell = 36; nfree = 1 };
      let levels =
        parse
          (String.concat "\n"
             [
               "params n";
               "gadget level(s, base):";
               "  for 0 <= k < 4:";
               "    measure Z q[base + k + 4·s] Z anc[k] -> m[k]";
               "gadget down(base):";
               "  for 3 > s >= 0:";
               "    level(s, base)";
               "gadget up(base):";
               "  for 0 <= s < 3:";
               "    level(s, base)";
               "program[q: 64, c: 8]:";
               "  down(0)";
               "  up(16)";
               "";
             ])
      in
      let copied, wlog = Split_residues.apply levels in
      check "window copies: the descending loop is unrolled, and the ascending one"
        (List.exists (fun l -> contains l "loop over s unrolled completely (3 trips, descending") wlog
        && List.exists (fun l -> contains l "loop over s unrolled completely (3 trips;") wlog);
      let order name =
        match
          List.find_opt
            (fun g ->
              String.length g.gname >= String.length name + 2
              && String.sub g.gname 0 (String.length name + 2) = name ^ "__")
            copied.gadgets
        with
        | Some g -> List.map (fun (callee, _) -> callee) (Split_residues.calls g.gbody)
        | None -> []
      in
      let level_of callee = List.find_opt (fun v -> contains callee (Printf.sprintf "s_v%d" v)) [ 0; 1; 2 ] in
      check "window copies: the copy of the descending gadget calls the levels' copies from the top down"
        (List.map level_of (order "down") = [ Some 2; Some 1; Some 0 ]);
      check "window copies: the copy of the ascending gadget calls them from the bottom up"
        (List.map level_of (order "up") = [ Some 0; Some 1; Some 2 ]));
  (* the pins of a window copy (Split_residues.attach_pins) name the copy's formals as R1 lowered them: a formal
     that shadows a program parameter is renamed by the hygiene (`m` -> `qecParamN`), and a pin written with the
     source name would state a fact about the parameter (in CainXu, `numMults = 3029` read as the
     parameter, 606) *)
  let shadow =
    parse
      "params m\n\
       code surface d=1\n\
       gadget leaf(m, b):\n\
      \  frame X data[b + m]\n\
       program[q: 8, c: 8]:\n\
      \  leaf(2, 1)\n"
  in
  let lowered = (Rules1.compile (Code.of_name "surface" 1) shadow).Rules1.file in
  let normalized = Qppm_admission.source (Qppm_admission.prepare shadow) in
  let renamed =
    match find_gadget normalized "leaf" with
    | Some g -> List.hd g.gparams
    | None ->
        check "leaf normalized" false;
        ""
  in
  check "the shadowing formal is renamed" (renamed <> "m");
  let pinned, dropped =
    Split_residues.attach_pins ~source:shadow ~normalized [ ("leaf", [ ("m", 2); ("gone", 5) ]) ] lowered
  in
  let leaf = List.find (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = "leaf") pinned.Qec_ast.gadgets in
  let pins =
    List.filter_map
      (fun (c : Requires.clause) ->
        match c.Requires.disj with
        | [ { Requires.rel = Requires.Eq; lhs = Gexpr.Var x; rhs = Gexpr.Lit v } ] -> Some (x, v)
        | _ -> None)
      leaf.Qec_ast.grequires
  in
  check "the pin names the lowered formal" (List.mem (renamed, 2) pins);
  check "no pin names the program parameter" (not (List.mem_assoc "m" pins));
  check "a pin on a formal the gadget does not have is reported" (dropped = [ ("leaf", "gone = 5") ]);
  check "a copy with pins that was not lowered is refused"
    (match Split_residues.attach_pins ~source:shadow ~normalized [ ("nope", [ ("m", 1) ]) ] lowered with
    | _ -> false
    | exception Failure _ -> true);
  print_endline "split residues: window-copy pins name the lowered formals";
  print_endline
    "split residues: same traces at n = 0..7, copies made, loop unrolled in order, unchanged without a \
     residue choice"
