open Formalrv_compile
open Gexpr

let require label yes = if not yes then failwith("natural inequality: " ^ label)
let () =
  let x=Var "x" and y=Var "y" and base=Var "base" in
  require "power lower bound" (Nat_inequality.le (Add(x,Lit 1)) (Pow(Lit 2,x)));
  require "monus cannot be canceled without evidence"
    (not(Nat_inequality.le (Add(Sub(x,y),y)) x));
  require "false monus cancellation refused"
    (not(Nat_inequality.le (Sub(Add(x,Lit 1),y)) (Add(Sub(x,y),Lit 0))));
  let earlier=Add(Add(Sub(Sub(Add(base,Pow(Lit 2,x)),x),Lit 1),y),y) in
  let later=Add(Add(Add(base,Mul(Lit 2,Sub(Pow(Lit 2,x),x))),Mul(Lit 4,y)),Lit 1) in
  require "separated paper record ranges" (Nat_inequality.le (Add(earlier,Lit 1)) later);
  require "reverse paper range ordering refused" (not(Nat_inequality.le later earlier));
  let product=Mul(Sub(Pow(Lit 2,x),Lit 1),Pow(Lit 2,Sub(y,x))) in
  require "nested lookup record displacement" (Nat_inequality.le x product);
  (* Pinnacle.prog's pnLookup map, specialized to its admitted w1=7 slice.
     These are the corresponding parsed program geometry clauses, not
     additional assumptions about the selected mask or its 16 inner bits. *)
  let paper_facts = Code_layout.facts_of_requires (Requires.parse
    "24 <= f ∧ 18 <= ell ∧ f + 3 <= D ∧ pnAcc = m ∧ pnD = pnAcc + f ∧ pnR = pnD + D ∧ pnA = pnR + ell ∧ pnB = pnA + D ∧ pnTop = pnB + D + 1") in
  require "paper geometry clauses parsed" (List.length paper_facts = 15);
  let trailing = List.fold_left (fun sum r ->
    Add (sum, Sub (Lit 1, Mod (Var "mask", Lit (1 lsl r)))))
    (Lit 0) (List.init 16 (fun r -> r + 1)) |> fold in
  let zero_quotient n = Sub (Lit 1, Div (Lit n, Add (trailing, Lit 1))) in
  let lo = zero_quotient 7 and hi = zero_quotient 13 in
  let selected = Add (Add (
    Mul (Sub (Lit 1, lo), Add (Var "pnR", trailing)),
    Mul (Sub (lo, hi), Sub (Add (Var "pnB", trailing), Lit 7))),
    Mul (hi, Add (Var "pnA", Sub (trailing, Lit 13)))) in
  require "sixteen trailing-bit terms need no individual cases"
    (Nat_inequality.le trailing (Lit 16));
  require "actual lookup selector stays above the processing-bank origin"
    (Nat_inequality.le ~hyps:paper_facts ~monus:true (Var "m") selected);
  require "ordered quotient thresholds retain their shared branch condition"
    (Nat_inequality.le_core ~hyps:[Add (trailing, Lit 1), Lit 7]
      (Add (trailing, Lit 1)) (Lit 13));
  require "actual lookup selector stays below the processing-bank endpoint"
    (Nat_inequality.le ~hyps:paper_facts ~monus:true (Add (selected, Lit 1)) (Var "pnTop"));
  let banks = Code_layout.parse ~declared:[]
    "Memory steane d=3 wires=[0,m)\nProcessing surface d=3 wires=[m,pnTop)\n" in
  require "actual lookup selector resolves through the compiler family finder"
    (Code_layout.with_facts paper_facts (fun () ->
      let family, _, _ = Code_layout.resolve banks ~binders:[] selected in
      family = "Processing"));
  require "actual lookup selector does not lie wholly below pnR"
    (not (Nat_inequality.le ~hyps:paper_facts ~monus:true (Add (selected, Lit 1)) (Var "pnR")));
  require "quotient predicate needs a positive divisor"
    (Nat_inequality.branch_of (Sub (Lit 1, Div (x, y))) = None);
  require "quotient predicate rejects a zero divisor"
    (Nat_inequality.branch_of (Sub (Lit 1, Div (x, Lit 0))) = None);
  let predicate = Sub (Lit 1, Div (x, Add (y, Lit 1))) in
  require "complement and predicate share the same case node"
    (match Nat_inequality.branch_of predicate,
      Nat_inequality.branch_of (Sub (Lit 1, predicate)) with
     | Some a, Some b -> a.node = predicate && b.node = predicate
     | _ -> false);
  for n = 0 to 20 do for d = 1 to 17 do
    let eval = idx_eval (function "x" -> n | "y" -> d - 1 | _ -> 0) in
    let value = eval predicate in
    require "quotient-zero predicate agrees with existing arithmetic evaluator"
      (value = (if d <= n then 0 else 1));
    require "quotient complement agrees with existing arithmetic evaluator"
      (eval (Sub (Lit 1, predicate)) = 1 - value)
  done done;
  Printf.printf "natural inequalities: exact 16-term Pinnacle lookup selector and quotient predicate controls passed\n%!";
  let i=Var "i" and grad=Var "gradBits" and width=Var "D" and m=Var "m" in
  let gradient_facts = [Add(i,Lit 1),Sub(grad,Lit 1); grad,width; Mul(Lit 3,width),m] in
  List.iter (fun r ->
    let numerator = Add(m,Add(Mul(Lit 3,i),Lit r)) in
    let quotient = Div(numerator,m) in
    require "gradient raw quotient is exactly one under its actual trip bound"
      (Nat_inequality.le ~hyps:gradient_facts ~monus:true quotient (Lit 1) &&
       Nat_inequality.le ~hyps:gradient_facts ~monus:true (Lit 1) quotient);
    require "gradient quotient needs the register-width link"
      (Nat_inequality.branch_of ~hyps:[Add(i,Lit 1),Sub(grad,Lit 1);grad,width] quotient = None);
    let origin=Var (List.nth ["pnD";"pnA";"pnB"] r) in
    (* Two separately allocated but structurally equal quotients must be
       replaced together, including the occurrence used as a multiplier. *)
    let repeated = Div(Add(Var "m",Add(Mul(Lit 3,Var "i"),Lit r)),Var "m") in
    let selected = Add(Mul(Sub(Lit 1,quotient),numerator),
      Mul(repeated,Add(origin,Div(Add(Mul(Lit 3,i),Lit r),Lit 3)))) in
    require "gradient selected address resolves with actual compiler binder facts"
      (Code_layout.with_facts (paper_facts @ [grad,width;Mul(Lit 3,width),m]) (fun () ->
        let family,_,_=Code_layout.resolve banks ~binders:["i",Lit 0,Sub(grad,Lit 1)] selected in
        family="Processing"))) [0;1;2];
  require "raw zero quotient follows a strict numerator bound"
    (Nat_inequality.le ~hyps:[Add(x,Lit 1),y] (Div(x,y)) (Lit 0));
  require "raw unit quotient cannot be inferred without bounds"
    (Nat_inequality.branch_of (Div(x,y)) = None);
  require "equal numerator and divisor still need positivity"
    (Nat_inequality.branch_of ~hyps:[x,y;y,x] (Div(x,y)) = None);
  require "raw quotient rejects zero divisor"
    (Nat_inequality.branch_of ~hyps:[Lit 1,x] (Div(x,Lit 0)) = None);
  require "literal divisor leaves raw interval recognition to the existing core"
    (Nat_inequality.branch_of ~hyps:[x,Lit 3] (Div(x,Lit 2)) = None &&
     Nat_inequality.le ~hyps:[x,Lit 3] (Div(x,Lit 2)) (Lit 1));
  require "quotient lookup does not leak an answer between branch hypotheses"
    (Nat_inequality.le ~hyps:[Lit 1,y;Add(x,Lit 1),Mul(Lit 2,y)]
      (IfLt(x,y,Div(x,y),Sub(Lit 1,Div(x,y)))) (Lit 0));
  require "upper endpoint is strict: twice the divisor is not one"
    (not(Nat_inequality.le ~hyps:[Lit 1,y] (Div(Mul(Lit 2,y),y)) (Lit 1)));
  let quotient_checks=ref 0 in
  List.iter (fun hs ->
    match Nat_inequality.branch_of ~hyps:hs (Div(x,y)) with
    | Some branch when branch.settled ->
        for n=0 to 20 do for d=1 to 12 do
          let eval=idx_eval(function "x"->n|"y"->d|_->0) in
          if List.for_all(fun(a,b)->eval a<=eval b)hs then begin
            incr quotient_checks;
            require "settled quotient agrees with existing arithmetic evaluator"
              (eval(Div(x,y))=eval(fst branch.then_))
          end
        done done
    | _ -> failwith "natural inequality: expected a proved unit-interval quotient")
    [[Add(x,Lit 1),y];[Lit 1,y;y,x;Add(x,Lit 1),Mul(Lit 2,y)]];
  require "settled quotient controls cover nonempty intervals" (!quotient_checks > 100);
  Printf.printf "natural inequalities: gradient quotient0/1, actual banked selectors, zero/missing-bound refusals and %d evaluated instances passed\n%!" !quotient_checks;
  for xv=0 to 6 do for yv=0 to 6 do for bv=0 to 6 do
    let eval=idx_eval(function "x"->xv|"y"->yv|_->bv) in
    require "paper record range arithmetic" (eval earlier<eval later)
  done done done;
  (* Enumerate expression pairs and independently evaluate every accepted fact.
     Includes underflowing monus, empty ranges, nonlinear products and powers. *)
  let atoms=[Lit 0;Lit 1;Lit 2;x;y;Pow(Lit 2,x);Pow(Lit 2,y)] in
  let terms=atoms @ List.concat_map(fun a->List.concat_map(fun b->
    [Add(a,b);Sub(a,b);Mul(a,b)]) atoms) atoms in
  let accepted=ref 0 in
  List.iter(fun a->List.iter(fun b->if Nat_inequality.le a b then begin
    incr accepted;
    for xv=0 to 5 do for yv=0 to 5 do
      let eval=idx_eval(fun name->if name="x" then xv else yv) in
      require "accepted inequality contradicted by independent evaluation" (eval a<=eval b)
    done done
  end) terms) terms;
  (* -- 2026-10-04: path-sensitive conditionals, monus cases, floor quotients, derived facts -- *)
  let rec ev env e = match e with
    | Lit n -> n | Var v -> env v
    | Add (a, b) -> ev env a + ev env b
    | Sub (a, b) -> max 0 (ev env a - ev env b)
    | Mul (a, b) -> ev env a * ev env b
    | Div (a, b) -> let d = ev env b in if d = 0 then 0 else ev env a / d
    | Mod (a, b) -> let d = ev env b in if d = 0 then ev env a else ev env a mod d
    | Pow (a, b) -> int_of_float (float_of_int (ev env a) ** float_of_int (ev env b))
    | IfLt (a, b, t, f) -> if ev env a < ev env b then ev env t else ev env f
    | _ -> failwith "ev" in
  let j = Var "j" and z = Var "z" in
  (* min(6, 20 - 6j): z + 1 <= min(6, 20 - 6j) with j + 1 <= 4 *)
  let minb = IfLt (Lit 6, Sub (Lit 20, Mul (Lit 6, j)), Lit 6, Sub (Lit 20, Mul (Lit 6, j))) in
  let hyps = [ Add (j, Lit 1), Lit 4; Add (z, Lit 1), minb ] in
  require "a min bound: z + 1 <= 6" (Nat_inequality.le ~hyps (Add (z, Lit 1)) (Lit 6));
  require "a min bound: z + 6j + 1 <= 20 (the second branch, with the first as a fact)"
    (Nat_inequality.le ~hyps ~monus:true (Add (Add (z, Mul (Lit 6, j)), Lit 1)) (Lit 20));
  require "a min bound does not give z + 6j + 1 <= 19"
    (not (Nat_inequality.le ~hyps ~monus:true (Add (Add (z, Mul (Lit 6, j)), Lit 1)) (Lit 19)));
  (* the Iverson bracket form of the same comparison *)
  let d = Sub (Sub (Lit 20, Mul (Lit 6, j)), Lit 6) in
  let g = Sub (Lit 1, Sub (Lit 1, d)) in
  let bracket = Add (Mul (g, Lit 6), Mul (Sub (Lit 1, g), Sub (Lit 20, Mul (Lit 6, j)))) in
  let bhyps = [ Add (j, Lit 1), Lit 4; Add (z, Lit 1), bracket ] in
  require "a bracket bound: z + 6j + 1 <= 20" (Nat_inequality.le ~hyps:bhyps ~monus:true (Add (Add (z, Mul (Lit 6, j)), Lit 1)) (Lit 20));
  require "a bracket bound does not give z + 6j + 1 <= 19"
    (not (Nat_inequality.le ~hyps:bhyps ~monus:true (Add (Add (z, Mul (Lit 6, j)), Lit 1)) (Lit 19)));
  (* a monus is cased: x - 1 <= 2 from x <= 3 *)
  require "monus cases: x - 1 <= 2 from x <= 3" (Nat_inequality.le ~hyps:[ x, Lit 3 ] ~monus:true (Sub (x, Lit 1)) (Lit 2));
  require "monus cases: x - 1 <= 1 is not implied by x <= 3" (not (Nat_inequality.le ~hyps:[ x, Lit 3 ] ~monus:true (Sub (x, Lit 1)) (Lit 1)));
  (* a floor quotient: (3j + z) / 2 + 1 <= 6 from 3j + z <= 11 *)
  let h11 = [ Add (Mul (Lit 3, j), z), Lit 11 ] in
  require "a floor quotient is bounded by its numerator" (Nat_inequality.le ~hyps:h11 (Add (Div (Add (Mul (Lit 3, j), z), Lit 2), Lit 1)) (Lit 6));
  require "a floor quotient: not 5" (not (Nat_inequality.le ~hyps:h11 (Add (Div (Add (Mul (Lit 3, j), z), Lit 2), Lit 1)) (Lit 5)));
  (* a hypothesis used as many times as its coefficient needs: 15 j + 1600 <= 1791 from j <= 4 *)
  require "a hypothesis is used with its multiplicity" (Nat_inequality.le ~hyps:[ j, Lit 4 ] (Add (Mul (Lit 15, j), Lit 1600)) (Lit 1791));
  require "multiplicity still refuses the false bound" (not (Nat_inequality.le ~hyps:[ j, Lit 4 ] (Add (Mul (Lit 15, j), Lit 1600)) (Lit 1659)));
  (* derived facts: 1 <= (y - c) gives c + 1 <= y; a monus below 0 gives its minuend below *)
  let w = Var "w" in
  require "a positive monus is the difference" (Nat_inequality.le ~hyps:[ Lit 1, Sub (y, w) ] (Add (w, Lit 1)) y);
  require "a possibly-zero monus is not" (not (Nat_inequality.le ~hyps:[ Lit 0, Sub (y, w) ] (Add (w, Lit 1)) y));
  require "a vanishing monus bounds its minuend" (Nat_inequality.le ~hyps:[ Sub (y, w), Lit 0 ] y w);
  (* a monus whose subtrahend is provably the smaller needs no proof for the case where it is 0
     (the shape of a descending address wire: base + w - (i + 1) with i + 1 <= w) *)
  let pv = Var "p" and av = Var "a" and top = Var "top" in
  let desc = Add (Sub (Add (av, w), Add (z, Lit 1)), Lit 1) in
  let dh = [ Add (z, Lit 1), w; Add (av, w), pv; Add (pv, Lit 1), top ] in
  require "a descending wire stays below top: a + w - (z + 1) + 1 <= top" (Nat_inequality.le ~hyps:dh ~monus:true desc top);
  require "without the link to top it is not proved"
    (not (Nat_inequality.le ~hyps:(List.filteri (fun k _ -> k < 2) dh) ~monus:true desc top));
  (* soundness: every accepted fact over conditionals, monus and quotients holds at all assignments *)
  let cond_atoms = [ Lit 0; Lit 1; Lit 3; x; y; Sub (x, y); IfLt (x, y, x, y); IfLt (x, Lit 3, Lit 2, y); Div (x, Lit 2) ] in
  let cond_terms = cond_atoms @ List.concat_map (fun a -> List.concat_map (fun b -> [ Add (a, b); Sub (a, b) ]) cond_atoms) cond_atoms in
  let cond_hyps = [ []; [ x, Lit 3 ]; [ Add (x, Lit 1), y ]; [ y, Lit 2; Lit 1, x ] ] in
  let cond_accepted = ref 0 in
  List.iter (fun hs -> List.iter (fun a -> List.iter (fun b ->
    if Nat_inequality.le ~hyps:hs ~monus:true a b then begin
      incr cond_accepted;
      for xv = 0 to 6 do for yv = 0 to 6 do
        let env name = if name = "x" then xv else yv in
        if List.for_all (fun (l, r) -> ev env l <= ev env r) hs then
          require "accepted conditional fact contradicted by independent evaluation" (ev env a <= ev env b)
      done done
    end) cond_terms) cond_terms) cond_hyps;
  require "conditional inequalities were accepted" (!cond_accepted > 100);
  Printf.printf "natural inequalities: separated source record ranges, %d accepted facts at 36 assignments, %d conditional/monus/quotient facts under hypotheses, path-sensitive bounds\n" !accepted !cond_accepted
