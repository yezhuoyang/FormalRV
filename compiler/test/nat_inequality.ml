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
  Printf.printf "natural inequalities: separated source record ranges and %d accepted facts checked at 36 assignments\n" !accepted
