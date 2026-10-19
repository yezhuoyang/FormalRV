open Formalrv_compile
open Gexpr

let require label yes = if not yes then failwith("natural inequality: " ^ label)
let () =
  let x=Var "x" and y=Var "y" and base=Var "base" in
  let z=Var "z" in
  let certificate=Nat_inequality.linear_certificate in
  let xy=Z.of_int (-1),[y,Z.one;x,Z.minus_one] in
  let yz=Z.of_int (-2),[z,Z.one;y,Z.minus_one] in
  let xz=Z.of_int (-3),[z,Z.one;x,Z.minus_one] in
  require "linear certificate combines two authored inequalities" (certificate [xy;yz] xz);
  require "linear certificate refuses the reversed conclusion"
    (not(certificate [xy;yz] (Z.of_int (-1),[x,Z.one;z,Z.minus_one])));
  require "linear certificate refuses a missing link" (not(certificate [yz] xz));
  require "linear certificate does not reverse an authored fact"
    (not(certificate [Z.of_int (-1),[x,Z.one;y,Z.minus_one];yz] xz));
  let half=Div(x,Lit 2) and third=Div(x,Lit 3) in
  let bound atom=Z.of_int (-5),[atom,Z.one] in
  require "linear certificate accepts an exact opaque atom bound"
    (certificate [bound half] (bound half));
  require "linear certificate keeps differently shaped quotient atoms distinct"
    (not(certificate [bound half] (bound third)));
  require "linear certificate cannot retain facts from an earlier context"
    (not(certificate [] (bound half)) && not(certificate [bound third] (bound half)));
  require "linear certificate does not confuse user names with local atom IDs"
    (not(certificate [bound (Var "0")] (bound (Var "1"))));
  require "linear certificate leaves natural monus opaque"
    (not(certificate [] (Z.zero,[x,Z.one;y,Z.minus_one;Sub(x,y),Z.minus_one])));
  List.iter (fun coefficient ->
    let constant=coefficient,[x,Z.one] and term=Z.zero,[x,coefficient] in
    require "linear certificate refuses an unrepresentable constant even in a direct hypothesis"
      (not(certificate [constant] constant));
    require "linear certificate refuses an unrepresentable coefficient even in a direct hypothesis"
      (not(certificate [term] term)))
    [Z.succ(Z.of_int max_int);Z.pred(Z.of_int min_int);Z.of_int min_int];
  Printf.printf "natural inequalities: checked linear certificates, context/atom isolation, coefficient refusals and opaque monus passed\n%!";
  require "power lower bound" (Nat_inequality.le (Add(x,Lit 1)) (Pow(Lit 2,x)));
  let twice_half=Div(Mul(Lit 2,x),Lit 2) in
  require "finite core divides an exact linear multiple"
    (Nat_inequality.le_core ~certificates:true x twice_half);
  require "exact division includes every coefficient and the constant"
    (Nat_inequality.le_core ~certificates:true (Add(Add(x,y),Lit 1))
      (Div(Add(Add(Mul(Lit 2,x),Mul(Lit 2,y)),Lit 2),Lit 2)));
  require "exact division cannot round a remainder upward"
    (not(Nat_inequality.le_core ~certificates:true (Add(x,Lit 1))
      (Div(Add(Mul(Lit 2,x),Lit 1),Lit 2))));
  let quotient_index=Div(Add(Mul(Lit 3,x),Lit 2),Lit 3) in
  require "finite exact quotient floors a constant remainder in both directions"
    (Nat_inequality.le_core ~certificates:true x quotient_index &&
     Nat_inequality.le_core ~certificates:true quotient_index x);
  let rounded_power=Div(Sub(Mul(Lit 3,Pow(Lit 2,x)),Lit 1),Lit 3) in
  let power_minus_one=Sub(Pow(Lit 2,x),Lit 1) in
  require "finite exact quotient floors a negative constant downward"
    (Nat_inequality.le_core ~certificates:true rounded_power power_minus_one &&
     Nat_inequality.le_core ~certificates:true power_minus_one rounded_power);
  let rounded_difference=Div(Sub(Add(Mul(Lit 3,Pow(Lit 2,x)),Lit 2),Mul(Lit 3,x)),Lit 3) in
  let power_minus_index=Sub(Pow(Lit 2,x),x) in
  require "finite exact quotient retains divisible negative coefficients"
    (Nat_inequality.le_core ~certificates:true rounded_difference power_minus_index &&
     Nat_inequality.le_core ~certificates:true power_minus_index rounded_difference);
  require "floor constant does not cancel an undecided underflow at zero"
    (not(Nat_inequality.le_core ~certificates:true
      (Add(Div(Sub(Mul(Lit 3,x),Lit 1),Lit 3),Lit 1)) x));
  require "constant remainder handling does not discard an indivisible variable coefficient"
    (not(Nat_inequality.le_core ~certificates:true
      (Div(Add(Add(Mul(Lit 3,x),y),Lit 2),Lit 3)) x));
  require "exact division keeps a possibly truncating numerator opaque"
    (not(Nat_inequality.le_core ~certificates:true x
      (Div(Sub(Mul(Lit 2,x),Mul(Lit 2,y)),Lit 2))));
  require "exact division does not cancel a zero divisor"
    (not(Nat_inequality.le_core ~certificates:true x (Div(Mul(Lit 2,x),Lit 0))));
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
  let zero_selected=Add(Mul(predicate,Add(base,x)),
    Mul(Div(x,Add(y,Lit 1)),Add(base,y))) in
  require "proved zero quotient skips its impossible positive arm"
    (Nat_inequality.le ~hyps:[x,y] ~monus:true ~finite:true base zero_selected);
  require "zero-quotient arm cannot invent a strict address bound"
    (not(Nat_inequality.le ~hyps:[x,y] ~monus:true ~finite:true
      (Add(base,Lit 1)) zero_selected));
  require "quotient zero needs a strict numerator bound"
    (not(Nat_inequality.le ~hyps:[Lit 1,y;x,y] ~monus:true ~finite:true (Div(x,y)) (Lit 0)));
  require "strictly negative monus selects its zero arm"
    (Nat_inequality.le ~hyps:[Add(x,Lit 1),y] ~monus:true ~finite:true (Sub(x,y)) (Lit 0));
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
  (* The pnRes target of gidneyLast is the actual nested source expression
     (3*i+2)/3, selected across the clean tails of the two D-bit registers. *)
  let ell=Var "ell" and w3=Var "w3" in
  let cut=Sub(Sub(width,ell),Lit 1) in
  let digit=Div(Add(Mul(Lit 3,i),Lit 2),Lit 3) in
  let quotient=Div(digit,cut) in
  let residue_predicate=Sub(Lit 1,quotient) in
  let residue_facts=paper_facts @ [Lit 2,w3;Add(ell,Mul(Lit 4,w3)),width;
    Add(Mul(Lit 3,ell),Lit 4),Mul(Lit 2,width)] in
  let residue_trip=(Add(i,Lit 1),ell)::residue_facts in
  let first=Add(Add(Add(Var "pnA",ell),Lit 1),digit) in
  let second=Add(Add(Add(Var "pnB",ell),Lit 1),Sub(digit,cut)) in
  let residue=Add(Mul(residue_predicate,first),Mul(quotient,second)) in
  require "quotient predicate uses positivity from the current branch only"
    (match Nat_inequality.branch_of ~hyps:[Lit 1,y] (Sub(Lit 1,Div(x,y))) with
     | Some branch -> not branch.settled
     | None -> false);
  require "pnRes derives divisor positivity through existing monus cases"
    (Nat_inequality.le ~hyps:residue_facts ~monus:true (Lit 1) cut);
  require "pnRes predicate still refuses without a positive-tail premise"
    (Nat_inequality.branch_of ~hyps:paper_facts residue_predicate=None);
  require "pnRes zero divisor cannot create a selector split"
    (Nat_inequality.branch_of ~hyps:residue_trip (Sub(Lit 1,Div(digit,Lit 0)))=None);
  require "pnRes nested source address stays in the Processing bank"
    (Code_layout.with_facts residue_facts (fun () ->
      let family,_,_=Code_layout.resolve banks ~binders:["i",Lit 0,ell] residue in
      family="Processing"));
  Code_layout.with_facts residue_facts (fun () ->
    let decide upper = Code_layout.by_trip_facts ~binders:["i",Lit 0,ell] residue
      (fun ~hyps wire -> if upper then
        Code_layout.prove_le ~hyps ~monus:true (Add(wire,Lit 1)) (Var "pnTop")
        else Code_layout.prove_le ~hyps ~monus:true (Var "m") wire) in
    require "pnRes direct call-site lower bound" (decide false);
    require "pnRes direct call-site upper bound" (decide true));
  let expanded_residue_facts=residue_facts @ Code_layout.facts_of_requires (Requires.parse
    "f <= 59 ∧ ell <= 25 ∧ D <= 2*ell + 2 ∧ 3*D <= m ∧ w3 <= 6 ∧ 2*w3 <= ell ∧ pnTop <= dim") in
  require "pnRes certificate path retains its lower bound with additional source width facts"
    (Code_layout.with_facts expanded_residue_facts (fun () ->
      Code_layout.by_trip_facts ~binders:["i",Lit 0,ell] residue
        (fun ~hyps wire -> Code_layout.prove_le ~hyps ~monus:true ~finite:true m wire)));
  List.iter (fun (index,q) ->
    let eval=idx_eval (function
      | "i"->index | "D"->30 | "ell"->18 | "w3"->2 | "f"->24
      | "m" | "pnAcc"->2048 | "pnD"->2072 | "pnR"->2102
      | "pnA"->2120 | "pnB"->2150 | "pnTop"->2181 | _->0) in
    require "pnRes branch boundary witness satisfies the source geometry"
      (List.for_all(fun(a,b)->eval a<=eval b) residue_trip);
    require "pnRes existing evaluator selects the expected tail at its boundary"
      (eval quotient=q && eval residue=eval(if q=0 then first else second)))
    [0,0;10,0;11,1;17,1];
  require "pnRes address is not wholly in the first register"
    (not(Nat_inequality.le ~hyps:residue_trip ~monus:true
      (Add(residue,Lit 1)) (Var "pnB")));
  Printf.printf "natural inequalities: actual pnRes nested address, both tails, source-positive divisor and missing/zero-divisor refusals passed\n%!";
  let k=Var "k" in
  let pow e=Pow(Lit 2,e) in
  require "power comparison uses the current exponent bound"
    (Nat_inequality.le ~hyps:[i,k] (pow i) (pow k));
  require "one exponent step covers an exact factor of two"
    (Nat_inequality.le ~hyps:[Add(i,Lit 1),k] (Mul(Lit 2,pow i)) (pow k));
  require "power comparison refuses a missing exponent bound"
    (not(Nat_inequality.le (pow i) (pow k)));
  require "power comparison refuses a reversed exponent bound"
    (not(Nat_inequality.le ~hyps:[Add(k,Lit 1),i] (pow i) (pow k)));
  require "equal exponents do not cover a factor of two"
    (not(Nat_inequality.le ~hyps:[i,k] (Mul(Lit 2,pow i)) (pow k)));
  require "predecessor exponent needs a positive boundary"
    (not(Nat_inequality.le ~hyps:[k,Lit 0] ~monus:true
      (Mul(Lit 2,pow(Sub(k,Lit 1)))) (pow k)));
  require "positive predecessor exponent retains exact doubling"
    (Nat_inequality.le ~hyps:[Lit 1,k] ~monus:true
      (Mul(Lit 2,pow(Sub(k,Lit 1)))) (pow k));
  let w4=Var "w4" and s=Var "S" in
  let half=Div(w4,Lit 2) in
  let width_upper=Sub(w4,half) in
  let product index =
    let choose=Sub(Lit 1,Div(width_upper,Add(index,Lit 1))) in
    Add(Mul(Sub(Lit 1,choose),Add(Add(Var "pnB",half),index)),
        Mul(choose,Add(Add(Var "pnA",pow half),Sub(index,width_upper)))) in
  let phase_facts=paper_facts @ [Lit 2,w4;w4,Lit 6;
    Add(pow half,pow width_upper),width] in
  let phase_binders=["S",Lit 1,pow i;"i",Lit 1,width_upper] in
  Code_layout.with_facts phase_facts (fun () ->
    List.iter (fun(label,wire) ->
      require ("actual pnPhase upper-half " ^ label ^ " bound")
        (Code_layout.by_trip_facts ~binders:phase_binders wire
          (fun ~hyps w -> Code_layout.prove_le ~hyps ~monus:true
            (Add(w,Lit 1)) (Var "pnTop"))))
      ["jA",product(Add(width_upper,s));
       "jTarget",product(Add(Add(width_upper,s),pow i))]);
  Printf.printf "natural inequalities: bounded power dominance, monus/zero controls and actual pnPhase upper-half addresses passed\n%!";
  (* Exact remaining mapped lookup operands: the address index is a bounded
     16-term expression, not an independent variable with an assumed range. *)
  let rank = List.fold_left (fun sum r ->
      Add(sum,Sub(Lit 1,Div(Lit(1 lsl r),Add(Var "mask",Lit 1)))))
      (Lit 0) (List.init 16 Fun.id) |> fold in
  let lookup a stack output width index =
    let pred threshold=Sub(Lit 1,Div(threshold,Add(index,Lit 1))) in
    let lo=pred width and high=Sub(Mul(Lit 2,width),Lit 1) in
    let hi=pred high in
    Add(Add(Mul(Sub(Lit 1,lo),Add(a,index)),
      Mul(Sub(lo,hi),Sub(Add(stack,index),width))),
      Mul(hi,Add(output,Sub(index,high)))) in
  let rank_wire=lookup (Var "pnR") (Var "pnB") (Var "pnA") (Lit 7)
      (Sub(rank,Lit 1)) in
  let trailing_wire=lookup (Var "pnB") (Add(Var "pnB",w4)) (Var "pnA") w4 trailing in
  Code_layout.with_facts paper_facts (fun () ->
    require "actual pnLoop1 rank16 mapped operand has the Processing lower bound"
      (Code_layout.by_trip_facts ~binders:["mask",Lit 1,Lit 128] rank_wire
        (fun ~hyps wire -> Code_layout.prove_le ~hyps ~monus:true ~finite:true (Var "m") wire)));
  Code_layout.with_facts (paper_facts @ [Lit 2,w4;w4,Lit 6]) (fun () ->
    require "actual pnAccumulate ctz16 mapped operand has the Processing upper bound"
      (Code_layout.by_trip_facts ~binders:["mask",Lit 1,pow w4] trailing_wire
        (fun ~hyps wire -> Code_layout.prove_le ~hyps ~monus:true ~finite:true
          (Add(wire,Lit 1)) (Var "pnTop"))));
  Printf.printf "natural inequalities: actual pnLoop1 rank16 and pnAccumulate ctz16 mapped bank bounds passed\n%!";
  let bits=Add(Mod(x,Lit 2),Mod(Div(y,Lit 2),Lit 2)) in
  let bounded a b=Code_layout.prove_le ~hyps:[] ~finite:true a b in
  require "call-site search reuses the existing literal interval for extracted bits"
    (bounded bits (Lit 2));
  require "literal interval does not strengthen a two-bit sum to one"
    (not(bounded bits (Lit 1)));
  require "zero modulus retains its unbounded dividend"
    (not(bounded (Mod(x,Lit 0)) (Lit 1)));
  require "symbolic modulus is not assumed positive or bounded"
    (not(bounded (Mod(x,y)) (Lit 1)));
  require "overflowing interval arithmetic cannot supply an inequality"
    (not(bounded (Add(Mul(Lit max_int,Mod(x,Lit 2)),Lit 1)) (Lit max_int)));
  Printf.printf "natural inequalities: reused interval bounds and false/zero/symbolic/overflow controls passed\n%!";
  let finite=Mul(x,Sub(Lit 8,x)) in
  require "finite scalar bounds check every allowed value"
    (Nat_inequality.le ~hyps:[Lit 2,x;x,Lit 6] ~monus:true ~finite:true finite (Lit 16));
  require "finite scalar bounds reject one false interior member"
    (not(Nat_inequality.le ~hyps:[Lit 2,x;x,Lit 6] ~monus:true ~finite:true finite (Lit 15)));
  require "finite scalar fallback cannot invent missing bounds"
    (not(Nat_inequality.le ~hyps:[Lit 2,x] ~monus:true ~finite:true (Mul(x,x)) (Lit 36)));
  require "finite scalar fallback refuses a domain beyond its existing split limit"
    (not(Nat_inequality.le ~hyps:[Lit 0,x;x,Lit 8] ~monus:true ~finite:true
      (Mul(x,x)) (Lit 49)));
  require "finite scalar fallback conservatively refuses unsupported index images"
    (not(Nat_inequality.le ~hyps:[Lit 2,x;x,Lit 6] ~finite:true
      (IfLt(x,Lit 3,Lit 100,Lit 100)) (Lit 0)));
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
  (* Pinnacle's release operand: a loop's trip fact `u + 1 <= 4` bounds the small binder that the
     finite check enumerates, so `v + 2^(3-u)` under `v + 1 <= 2^(3-u)` stays below 16, and not 15 *)
  let uv = Var "u" and vv = Var "v" in
  let pw = Pow (Lit 2, Sub (Lit 3, uv)) in
  let trip = [ Lit 0, uv; Add (uv, Lit 1), Lit 4; Lit 1, vv; Add (vv, Lit 1), pw ] in
  require "a trip fact u + 1 <= 4 bounds the enumerated binder: v + 2^(3-u) + 1 <= 16"
    (Nat_inequality.le ~hyps:trip ~monus:true ~finite:true (Add (Add (vv, pw), Lit 1)) (Lit 16));
  require "the trip-bounded enumeration refuses the false bound 15"
    (not (Nat_inequality.le ~hyps:trip ~monus:true ~finite:true (Add (Add (vv, pw), Lit 1)) (Lit 15)));
  require "without the trip fact the binder is not enumerated"
    (not (Nat_inequality.le ~hyps:(List.filteri (fun k _ -> k <> 1) trip) ~monus:true ~finite:true
           (Add (Add (vv, pw), Lit 1)) (Lit 16)));
  (* Pinnacle's index-to-wire selector: with every variable coefficient divisible, a remainder is
     the constant's, `(3*i+1) mod 3 = 1`, and a factor whose exact form is a constant scales the
     other, so the decided arms of `(1 - t mod 3)*(pnD + t/3) + (t mod 3) mod 2*(pnA + t/3)` reduce *)
  let iv = Var "i" in
  let t3 = Add (Mul (Lit 3, iv), Lit 1) in
  let arms = Add (Mul (Sub (Lit 1, Mod (t3, Lit 3)), Add (Var "pnD", Div (t3, Lit 3))),
                  Mul (Mod (Mod (t3, Lit 3), Lit 2), Add (Var "pnA", Div (t3, Lit 3)))) in
  require "a divisible remainder is the constant's: (3*i+1) mod 3 = 1"
    (Nat_inequality.le ~finite:true (Mod (t3, Lit 3)) (Lit 1) && Nat_inequality.le ~finite:true (Lit 1) (Mod (t3, Lit 3)));
  require "decided selector arms reduce to pnA + i"
    (Nat_inequality.le ~finite:true arms (Add (Var "pnA", iv)) && Nat_inequality.le ~finite:true (Add (Var "pnA", iv)) arms);
  require "the reduction is not a bound below pnA + i"
    (not (Nat_inequality.le ~finite:true arms (Add (Var "pnA", Sub (iv, Lit 1)))) );
  require "a non-divisible remainder stays opaque"
    (not (Nat_inequality.le ~finite:true (Mod (Add (Mul (Lit 2, iv), Lit 1), Lit 3)) (Lit 1)));
  require "the ordinary policy does not use these rules"
    (not (Nat_inequality.le (Mod (t3, Lit 3)) (Lit 1)));
  (* the selector's own-index arm: t = mx + (my - 1) < m under mx + my = m and 1 <= my, so the
     quotient bracket's positive arm is impossible; ruling it out needs the monus cased *)
  let mxv = Var "mx" and myv = Var "my" and mv = Var "m" in
  let ti = Add (mxv, Sub (myv, Lit 1)) in
  let qi = Div (ti, mv) in
  let own = Add (Mul (Sub (Lit 1, qi), ti), Mul (qi, Var "pnD")) in
  let own_hyps = [ Add (mxv, myv), mv; mv, Add (mxv, myv); Lit 1, mxv; Lit 1, myv ] in
  require "the own-index arm of the selector stays below m"
    (Nat_inequality.le ~hyps:own_hyps ~monus:true ~finite:true (Add (own, Lit 1)) mv);
  require "without 1 <= my the own-index arm is not proved below m"
    (not (Nat_inequality.le ~hyps:(List.filteri (fun k _ -> k <> 3) own_hyps) ~monus:true ~finite:true (Add (own, Lit 1)) mv));
  (* soundness of the finite-policy rules: every accepted fact holds at all assignments *)
  let mod_atoms = [ Lit 0; Lit 1; x; y; Mod (Add (Mul (Lit 3, x), Lit 1), Lit 3); Mod (x, Lit 3); Div (Add (Mul (Lit 3, x), Lit 2), Lit 3);
                    Mul (Sub (Lit 1, Mod (Add (Mul (Lit 2, x), Lit 2), Lit 2)), y); Mul (Mod (x, Lit 2), y) ] in
  let mod_terms = mod_atoms @ List.concat_map (fun a -> List.map (fun b -> Add (a, b)) mod_atoms) mod_atoms in
  let mod_accepted = ref 0 in
  List.iter (fun hs -> List.iter (fun a -> List.iter (fun b ->
    if Nat_inequality.le ~hyps:hs ~finite:true a b then begin
      incr mod_accepted;
      for xv = 0 to 6 do for yv = 0 to 6 do
        let env name = if name = "x" then xv else yv in
        if List.for_all (fun (l, r) -> ev env l <= ev env r) hs then
          require "accepted remainder/product fact contradicted by independent evaluation" (ev env a <= ev env b)
      done done
    end) mod_terms) mod_terms) [ []; [ x, Lit 3 ]; [ Add (x, Lit 1), y ] ];
  require "remainder/product facts were accepted" (!mod_accepted > 100);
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
