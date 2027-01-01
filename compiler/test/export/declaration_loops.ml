open Formalrv_compile
open Gexpr
open Sys_ast
open Sys_census

let failures = ref []
let check name ok = if not ok then failures := name :: !failures
let site e = Op (mk (Gate1q "H") ~sites:[ site_at RData e ])
let loop v lo hi body = ForRange (v, lo, hi, Lit 100, body)

let eval env =
  idx_eval (fun key ->
      match List.assoc_opt key env with
      | Some n -> n
      | None -> failwith ("unbound declaration variable " ^ key))

let check_bound name env expected body =
  let actual = eval env (totals_env [] body).t_data in
  check name (expected <= actual)

let () =
  let i = Var "i" in
  check_bound "decreasing addresses need the first trip" [] 11
    (loop "i" (Lit 0) (Lit 4) (site (Sub (Lit 10, i))));
  check_bound "changing denominator needs its lower endpoint" [] 25
    (loop "i" (Lit 0) (Lit 4) (site (Div (Lit 24, Add (i, Lit 1)))));
  check_bound "interior remainder peak exceeds both endpoints" [] 3
    (loop "i" (Lit 0) (Lit 4) (site (Mod (i, Lit 3))));
  check_bound "table entries require a prefix maximum"
    [ ("addresses[0]", 8); ("addresses[1]", 1); ("addresses[2]", 9); ("addresses[3]", 0) ]
    10
    (loop "i" (Lit 0) (Lit 4) (site (Arr ("addresses", i))));
  check_bound "nested decreasing addresses retain the enclosing range" [] 11
    (loop "i" (Lit 0) (Lit 4) (loop "j" (Lit 0) (Add (i, Lit 1)) (site (Sub (Lit 10, Var "j")))));
  check_bound "shadowed loop endpoint belongs to the outer scope" [] 11
    (loop "i" (Lit 0) (Lit 4) (loop "i" (Lit 0) (Add (i, Lit 1)) (site (Sub (Lit 10, i)))));
  check "literal empty loops contribute no declaration"
    ((totals_env [] (loop "i" (Lit 4) (Lit 2) (site (Lit 999)))).t_data = Lit 0);
  check_bound "fresh temporary cannot capture an existing parameter"
    [ ("rv_declaration_bound0", 100) ]
    104
    (loop "i" (Lit 0) (Lit 4) (site (Add (Var "rv_declaration_bound0", i))));
  check "unsupported nonlinear exponent bounds are explicit refusals"
    (try
       ignore (totals_env [] (loop "i" (Lit 0) (Var "n") (site (Pow (i, i)))));
       false
     with Gexpr.Refused _ -> true);
  let expressions =
    [
      i;
      Sub (Lit 10, i);
      Div (Lit 24, Add (i, Lit 1));
      Mod (i, Lit 3);
      Mod (Lit 24, Add (i, Lit 1));
      Mul (i, Sub (Lit 10, i));
      Pow (Lit 2, Mod (i, Lit 4));
      Arr ("addresses", Mod (i, Lit 4));
      Add (i, Var "offset");
    ]
  in
  let probes = ref 0 in
  List.iter
    (fun expression ->
      let body =
        Op
          (mk (RequestMagic 0)
             ~sites:[ site_at RData expression ]
             ~work:[ site_at RAnc expression ]
             ~reads:[ { rreg = CRec; rbase = expression; rlen = Lit 1 } ]
             ~writes:[ { rreg = CSyn; rbase = expression; rlen = Lit 1 } ])
      in
      let inferred = totals_env [] (loop "i" (Var "lo") (Var "hi") body) in
      for lo = 0 to 4 do
        for hi = 0 to 8 do
          for offset = 0 to 3 do
            let env =
              [
                ("lo", lo);
                ("hi", hi);
                ("offset", offset);
                ("addresses[0]", 8);
                ("addresses[1]", 1);
                ("addresses[2]", 9);
                ("addresses[3]", 0);
              ]
            in
            let caps =
              List.map (eval env) [ inferred.t_data; inferred.t_anc; inferred.t_c; inferred.t_syn ]
            in
            for value = lo to hi - 1 do
              let endpoint = eval (("i", value) :: env) expression + 1 in
              check "all four register ceilings cover every actual iteration"
                (List.for_all (fun cap -> endpoint <= cap) caps);
              incr probes
            done
          done
        done
      done)
    expressions;
  check "large loop bounds are inferred without enumerating iterations"
    ((totals_env [] (loop "i" (Lit 0) (Lit 100000000) (site (Mod (i, Lit 3))))).t_data = Lit 3);
  match List.rev !failures with
  | [] ->
      Printf.printf "declaration loops: ten controls and %d four-register iteration checks passed\n" !probes
  | bad -> failwith (String.concat "; " bad)
