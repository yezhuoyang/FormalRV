(* Normalize existing non-affine MGen placements by capture-avoiding source
   inlining. No syntax extension, change to production progc, or claim of a
   Lean compiler certificate. Affine-only files are returned unchanged.
   Table placements and recursive mapped closures are refused explicitly.
   Production callers must first use Progc.elaborate to resolve reversed
   declarations and gadget-local record bases. *)
open Gexpr
open Prog

exception Refused of string
let refuse s = raise (Refused ("map inlining: " ^ s))

let affine = function
  | MGen (Var v) when v = idx_var -> true
  | MGen (Add (a,b)) ->
      (a=Var idx_var && not (mentions_e idx_var b)) ||
      (b=Var idx_var && not (mentions_e idx_var a))
  | _ -> false

let rec needed = function
  | CCall (_,_,m) -> not (affine m)
  | CSeq (a,b) | CIte (_,a,b) -> needed a || needed b
  | CCif (_,b) | CCifPar (_,_,_,_,b) | CCtrl (_,b) | CEmbed (_,b)
  | CForRange (_,_,_,b) | CForRangeH (_,_,_,b) | CForRangeDown (_,_,b) -> needed b
  | _ -> false

type report = { inlined_calls : int; visited_nodes : int }

let apply ?(node_limit=200000) (file : prog_file) =
  if not (List.exists (fun g -> needed g.dbody) file.fgadgets ||
          List.exists (fun p -> needed p.pbody) file.fprograms) then
    file, {inlined_calls=0;visited_nodes=0}
  else begin
    (* All names, including sum binders, are reserved before generating any.
       A fresh binder can never capture a caller expression or a frozen map. *)
    let used = Hashtbl.create 128 in
    let add v = Hashtbl.replace used v () in
    let rec names_e = function
      | Var v -> add v | Lit _ -> ()
      | Add(a,b) | Sub(a,b) | Mul(a,b) | Div(a,b) | Mod(a,b) | Pow(a,b) ->
          names_e a; names_e b
      | Arr(n,e) | TableMax(n,e) -> add n; names_e e
      | IfLt(a,b,c,d) -> List.iter names_e [a;b;c;d]
      | RecBand(a,b,c) -> List.iter names_e [a;b;c]
      | Sum(v,n,b) -> add v; names_e n; names_e b in
    let names_p = function PIsZero e | PNonzero e -> names_e e
      | PTestBit(a,b) -> names_e a;names_e b in
    let rec names = function
      | CSkip -> ()
      | CX_ q | CH q -> names_e q
      | CCXg(a,b) | CRz(a,b) | CMeasure(a,b) -> names_e a;names_e b
      | CCCX(a,b,c) -> List.iter names_e [a;b;c]
      | CSeq(a,b) -> names a;names b
      | CCtrl(q,b) | CEmbed(q,b) | CCif(q,b) -> names_e q;names b
      | CCifPar(v,n,s,p,b) -> add v;names_e n;names_e s;names_p p;names b
      | CForRange(v,l,h,b) | CForRangeH(v,l,h,b) ->
          add v;names_e l;names_e h;names b
      | CForRangeDown(v,h,b) -> add v;names_e h;names b
      | CIte(p,a,b) -> names_p p;names a;names b
      | CCall(n,args,m) -> add n;List.iter names_e args;
          (match m with MGen e -> names_e e | MTable es -> List.iter names_e es) in
    List.iter add file.fparams;
    List.iter (fun g -> add g.dname;List.iter add g.dparams;
      names_e g.dwidth;names_e g.dcwidth;names g.dbody) file.fgadgets;
    List.iter (fun p -> names_e p.pqubits;names_e p.precords;names p.pbody) file.fprograms;
    let cursor=ref 0 in
    let rec fresh () =
      let v="mapLocal" ^ string_of_int !cursor in incr cursor;
      if Hashtbl.mem used v then fresh () else (add v;v) in
    (* Reuse source substitution after freshening expression binders. *)
    let rec alpha_sum = function
      | Sum(v,n,b) -> let w=fresh () in
          Sum(w,alpha_sum n,alpha_sum (subst_e [v,Var w] b))
      | Add(a,b) -> Add(alpha_sum a,alpha_sum b)
      | Sub(a,b) -> Sub(alpha_sum a,alpha_sum b)
      | Mul(a,b) -> Mul(alpha_sum a,alpha_sum b)
      | Div(a,b) -> Div(alpha_sum a,alpha_sum b)
      | Mod(a,b) -> Mod(alpha_sum a,alpha_sum b)
      | Pow(a,b) -> Pow(alpha_sum a,alpha_sum b)
      | Arr(n,e) -> Arr(n,alpha_sum e)
      | TableMax _ -> refuse "tableMax has no source substitution image"
      | IfLt(a,b,c,d) -> IfLt(alpha_sum a,alpha_sum b,alpha_sum c,alpha_sum d)
      | RecBand(a,b,c) -> RecBand(alpha_sum a,alpha_sum b,alpha_sum c)
      | e -> e in
    let expr aliases e = subst_e aliases (alpha_sum e) in
    let pred aliases = function
      | PIsZero e -> PIsZero(expr aliases e)
      | PNonzero e -> PNonzero(expr aliases e)
      | PTestBit(a,b) -> PTestBit(expr aliases a,expr aliases b) in
    let calls=ref 0 and nodes=ref 0 in
    let rec walk stack aliases placement body =
      incr nodes;
      if !nodes>node_limit then refuse "explicit node limit exceeded";
      let e = expr aliases in
      let mapped q = match placement with None -> q
        | Some m -> subst_e [idx_var,q] m in
      let q x = mapped (e x) in
      let go = walk stack aliases placement in
      let bind v = let w=fresh () in w,(v,Var w)::List.remove_assoc v aliases in
      match body with
      | CSkip -> CSkip
      | CX_ x -> CX_(q x)
      | CH x -> CH(q x)
      | CCXg(a,b) -> CCXg(q a,q b)
      | CCCX(a,b,c) -> CCCX(q a,q b,q c)
      | CRz(x,k) -> CRz(q x,e k)
      | CMeasure(x,r) -> CMeasure(q x,e r)
      | CCtrl(x,b) -> CCtrl(q x,go b)
      | CSeq(a,b) -> CSeq(go a,go b)
      | CCif(r,b) -> CCif(e r,go b)
      | CCifPar(v,n,s,p,b) ->
          let w,a=bind v in
          (* The parity binder scopes the selector/mask, not the guarded body. *)
          CCifPar(w,e n,expr a s,pred a p,go b)
      | CForRange(v,l,h,b) -> let w,a=bind v in
          CForRange(w,e l,e h,walk stack a placement b)
      | CForRangeH(v,l,h,b) -> let w,a=bind v in
          CForRangeH(w,e l,e h,walk stack a placement b)
      | CForRangeDown(v,h,b) -> let w,a=bind v in
          CForRangeDown(w,e h,walk stack a placement b)
      | CIte(p,a,b) -> CIte(pred aliases p,go a,go b)
      | CEmbed(off,b) ->
          (match placement with
           | None -> CEmbed(e off,go b)
           | Some _ -> walk stack aliases (Some(mapped(Add(e off,Var idx_var)))) b)
      | CCall(name,args,m) ->
          let actuals=List.map e args in
          let m=match m with
            | MGen x -> MGen(expr (List.remove_assoc idx_var aliases) x)
            | MTable _ -> refuse "finite table placement is not implemented" in
          if placement=None && affine m then CCall(name,actuals,m)
          else begin
            if List.mem name stack then refuse ("recursive mapped closure at " ^ name);
            let g=match List.find_opt (fun g -> g.dname=name) file.fgadgets with
              | Some g -> g | None -> refuse ("unknown mapped callee " ^ name) in
            if List.length g.dparams<>List.length actuals then refuse ("arity at " ^ name);
            let local=match m with MGen x -> x | _ -> assert false in
            let composed=mapped local in
            (* Callees have lexical scope: caller locals occur only in the
               already-substituted actuals and frozen placement. Carrying the
               caller aliases here would capture a callee's free globals. *)
            let aliases=List.combine g.dparams actuals in
            incr calls;
            walk (name::stack) aliases (Some composed) g.dbody
          end in
    let gadgets=List.map (fun g ->
      {g with dbody=walk [g.dname] [] None g.dbody}) file.fgadgets in
    let programs=List.map (fun p ->
      {p with pbody=walk [] [] None p.pbody}) file.fprograms in
    {file with fgadgets=gadgets;fprograms=programs},
      {inlined_calls= !calls;visited_nodes= !nodes}
  end
