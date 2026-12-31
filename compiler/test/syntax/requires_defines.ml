(* A `requires` conjunct is carried faithfully or dropped, never mangled.  The defines below
   are Gidney2025's shapes: `lookupVal` is a single-clause define over `anfFold`, which is
   defined by cases (`anfFold(0, ...)` and `anfFold(s+1, ...)`).  Expanding only the base
   case turned `lookupVal(w1, ...) = X` into `2^w1 = w1`, a false fact. *)
open Formalrv_compile

let fail fmt =
  Printf.ksprintf
    (fun s ->
      prerr_endline s;
      exit 1)
    fmt

let source =
  String.concat "\n"
    [
      "define bit(e, k)       = (e >> k) % 2";
      "define twice(x)        = 2*x";
      "define plus(a, b)      = a + b";
      "define fold(0, a, t)   = 0";
      "define fold(s+1, a, t) = fold(s, a, t) + Tanf[t + s]";
      "define look(a, t)      = fold(2^a, a, t)";
      "gadget g(n, base):";
      "  skip";
      "spec g:";
      "  requires (∀ j < n . look(n, base + j) = twice(j)) ∧ (∀ j < n . plus(twice(j), 1) ≠ base) ∧ \
       twice(base) < 2^n";
      "  ensures true";
      "";
    ]

let () =
  let dropped = ref [] in
  let on_drop _ c = dropped := c :: !dropped in
  let specs = Requires.of_qppm_text ~on_drop source in
  let r = match List.assoc_opt "g" specs with Some r -> Requires.to_string r | None -> fail "no spec g" in
  (* the case-defined table law is not carried, and is reported *)
  if List.length !dropped <> 1 then fail "expected one dropped conjunct, got %d" (List.length !dropped);
  if not (String.length (List.hd !dropped) > 0) then fail "empty drop report";
  (* the single-clause defines are expanded correctly *)
  if r <> "(\xe2\x88\x80 j < n . 2*j + 1 \xe2\x89\xa0 base) \xe2\x88\xa7 2*base < 2^n" then
    fail "carried requires differ: %S" r;
  (* nothing carried mentions the case-defined definition, nor a mangled fold *)
  let has sub =
    let n = String.length sub and m = String.length r in
    let rec go i = i + n <= m && (String.sub r i n = sub || go (i + 1)) in
    go 0
  in
  if has "Tanf" || has "look" || has "fold" then fail "mangled or unexpanded definition carried: %s" r;
  (* a defines list never contains a numeral-pattern clause or a clause of a case-defined name *)
  let defs = Requires.defines_of_text source in
  List.iter
    (fun n -> if List.mem_assoc n defs then fail "case-defined `%s` registered as a define" n)
    [ "fold" ];
  List.iter
    (fun n -> if not (List.mem_assoc n defs) then fail "simple define `%s` lost" n)
    [ "twice"; "plus"; "look" ];
  print_endline "requires_defines: ok"
