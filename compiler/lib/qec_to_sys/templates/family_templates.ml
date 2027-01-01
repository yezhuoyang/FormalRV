(* C2, family merges and cat checks, as emitted. *)

open Gexpr
open Sysc_ir
module T = Sysc_stab
open Fragment_simulation
open Merge_templates

(* Family merges and cat checks, as emitted

   The certificate of a family merge (above) is built at one member.  Here the statements P2
   emits for the merge itself (the rounds with their family loops, the cat preparation and
   reads, the decode and parities of the tail) are simulated at small instances: family sizes
   1, 2 and 3 with every mask pattern the parameters can produce, the blocks distinct.  At
   each instance the emitted circuit must measure the product of the fixed factors and of
   the members whose mask is 1, with the declared outcome.  Larger families follow by the
   uniformity of the template (the doubling layers of the cat and the per-member ladders),
   which is the part this check does not cover. *)
(* the instances simulated with members sharing a block *)
let shared_instances = ref 0

(* `cat-labels`: the families simulated at their first members only, and the contacts read of their whole emissions *)
let truncated_families = ref 0
let contacts_read = ref 0

(* `cat-labels`, a family too large to simulate at its own size: its emitted rounds are read gate by gate.  In
   every round, each member selected by a source cell has the controlled Paulis of its declared row on its
   declared block, each once from a cat qubit and nothing else under its guard, and every member of the range is
   there.  With the same emission simulated at the family's first members
   (`family_instances`), what is left unchecked of the whole merge is that the cat of its size is prepared and
   read as the simulated one is.  Only a `mask=input` family of one code is read; another is an obligation. *)
let check_contacts (code : Code.block) (c : Expand_env.merge_cert) (fn : Qec_ast.fan) : unit =
  incr truncated_families;
  match (fn.Qec_ast.fsrc, fold fn.Qec_ast.flo, fold fn.Qec_ast.fhi) with
  | Some fsrc, Lit lo, Lit hi when fn.Qec_ast.finput && fn.Qec_ast.frec = None && c.Expand_env.mc_multi = None
    -> (
      let member = fn.Qec_ast.ffactor in
      let n = code.Code.n in
      let eval sub e = idx_eval (fun x -> match List.assoc_opt x sub with Some k -> k | None -> 0) e in
      (* a round's contacts under each source cell *)
      let cells : (int, (int * string) list ref) Hashtbl.t = Hashtbl.create 4096 in
      let flush () =
        if Hashtbl.length cells > 0 then begin
          let base = eval [] fsrc in
          for v = lo to hi - 1 do
            let sub = [ (fn.Qec_ast.fbinder, v) ] in
            let row =
              Expand_operands.factor_row code member.Qec_ast.lkind (eval sub member.Qec_ast.logical)
            in
            let want =
              List.sort compare
                (List.map
                   (fun (q, p) -> ((eval sub member.Qec_ast.patch * n) + q, Expand_operands.ctrl_gate p))
                   row.Code.sites)
            in
            let got =
              match Hashtbl.find_opt cells (base + (v - lo)) with
              | Some l -> List.sort compare !l
              | None -> []
            in
            if got <> want then
              mismatch
                "%s: member %d of the family merge has %d contacts under its source cell, not the %d of its \
                 declared row"
                c.mc_unit v (List.length got) (List.length want);
            contacts_read := !contacts_read + List.length got
          done;
          if Hashtbl.length cells <> hi - lo then
            mismatch "%s: the family merge has contacts under %d source cells for %d members" c.mc_unit
              (Hashtbl.length cells) (hi - lo);
          Hashtbl.reset cells
        end
      in
      let rec walk ~top sub guard (p : prog) =
        match p with
        | Seq _ -> List.iter (walk ~top sub guard) (Sysc_ir.items p)
        | For (v, a, b, body) ->
            (* the loop over the rounds is the outermost one: each round is read on its own *)
            for i = eval sub a to eval sub b - 1 do
              walk ~top:false ((v, i) :: List.remove_assoc v sub) guard body;
              if top then flush ()
            done
        | Guard ([ BS (_, cell) ], body) when guard = None -> walk ~top sub (Some (eval sub cell)) body
        | Guard _ | GuardNot _ | Cases _ | Call _ ->
            mismatch "%s: the rounds of the family merge hold a statement the contact reading does not know"
              c.mc_unit
        | Op (G2 (g, QG _, QD d)) -> (
            match guard with
            | Some cell ->
                let l =
                  match Hashtbl.find_opt cells cell with
                  | Some l -> l
                  | None ->
                      let l = ref [] in
                      Hashtbl.replace cells cell l;
                      l
                in
                l := (eval sub d, g) :: !l
            | None -> ())
        | Op (G2 (_, _, QD _)) ->
            mismatch "%s: a contact of the family merge is not controlled by a cat qubit" c.mc_unit
        | _ -> ()
      in
      try
        walk ~top:true [] None c.mc_emitted;
        flush ()
      with Gexpr.Refused m | Failure m ->
        mismatch "%s: the family merge's contacts do not evaluate (%s)" c.mc_unit m)
  | _ ->
      obligations :=
        Printf.sprintf
          "%s: a family merge simulated at its first members only; its whole emission is not read (not a \
           `mask=input` family of one code over a literal range)"
          c.mc_unit
        :: !obligations

let family_instances (code : Code.block) (c : Expand_env.merge_cert) : int =
  match c.Expand_env.mc_fan with
  | None -> 0
  | Some fn when Expand_operands.is_port fn.Qec_ast.ffactor -> 0
  | Some whole ->
      (* `cat-labels`: the family simulated and its emitted statements (`mc_sim`): the merge's own, or the same
         emission at the first members of a family too large to simulate, whose whole emission is then read
         gate by gate (`check_contacts`) *)
      let fn, emitted =
        match c.Expand_env.mc_sim with Some (f, p) -> (f, p) | None -> (whole, c.mc_emitted)
      in
      if fn != whole then check_contacts code c whole;
      (* each factor's own code (a multi-family file: its family's), and the address of the
         members' family: the certified member's block address less its block index times n *)
      let codes =
        match c.Expand_env.mc_multi with
        | Some m -> Array.of_list m.Expand_env.mcodes
        | None -> Array.make (List.length c.mc_factors) code
      in
      let mcode = codes.(c.mc_fixed) in
      let n = mcode.Code.n in
      let family_base : idx =
        match c.Expand_env.mc_multi with
        | None -> Lit 0
        | Some m ->
            let rp, _, _ = List.nth c.mc_factors c.mc_fixed in
            Sub (List.nth m.Expand_env.mbases c.mc_fixed, Mul (rp, Lit n))
      in
      let fixed = List.filteri (fun i _ -> i < c.mc_fixed) c.mc_factors
      and fixed_sites = List.filteri (fun i _ -> i < c.mc_fixed) c.mc_sites in
      let member = fn.Qec_ast.ffactor in
      (* the variables the shape of the family depends on, and every other free variable *)
      let binders =
        fold_prog
          (fun acc -> function
            | For (v, _, _, _) -> v :: acc | Op (Parity (v, _, _, _, _, _)) -> v :: acc | _ -> acc)
          [] emitted
      in
      let seen = Hashtbl.create 32 in
      ignore
        (Unit_rewrites.map_idx_prog
           (fun e ->
             List.iter (fun v -> Hashtbl.replace seen v ()) (expr_vars e);
             e)
           emitted);
      let shape =
        List.sort_uniq compare
          (List.filter
             (fun v -> v <> fn.Qec_ast.fbinder && not (List.mem v binders))
             (List.concat_map expr_vars
                ([
                   fn.Qec_ast.flo;
                   fn.Qec_ast.fhi;
                   fn.Qec_ast.fmask;
                   member.Qec_ast.patch;
                   member.Qec_ast.logical;
                 ]
                @ List.map (fun (p, _, _) -> p) fixed)))
      in
      let others =
        List.filter
          (fun v -> (not (List.mem v shape)) && not (List.mem v binders))
          (Hashtbl.fold (fun v () acc -> v :: acc) seen [])
      in
      (* A family of literal size above 3 (a specialized register width) has no instance of
         size 1 to 3, and its cat is written out for that size: it is simulated at its own size,
         at the all-zero mask, the all-ones mask and two sampled ones (`words` picks what a
         source table's words read as; 0 is the small-instance mode). *)
      let literal_size =
        match (fold fn.Qec_ast.flo, fold fn.Qec_ast.fhi) with Lit a, Lit b -> b - a > 3 | _ -> false
      in
      let words = ref 0 in
      let table name k =
        match Hashtbl.find_opt Sys_ast.listing_tables name with
        | Some t when k >= 0 && k < Array.length t -> t.(k)
        | Some _ -> mismatch "%s: a table read outside `%s`" c.mc_unit name
        | None -> (
            (* a source table: any value *)
            match !words with
            | 0 -> Hashtbl.hash (name, k) land 7
            | 1 -> 0 (* every word zero: no member present *)
            | 2 -> (1 lsl 40) - 1 (* every low bit set: every member present *)
            | seed -> Hashtbl.hash (name, k, seed))
      in
      (* sampled words *)
      let env_of assign v =
        match List.assoc_opt v assign with
        | Some x -> x
        | None -> (
            match String.index_opt v '[' with
            | Some i ->
                table (String.sub v 0 i) (int_of_string (String.sub v (i + 1) (String.length v - i - 2)))
            | None -> 0)
      in
      (* around every literal divisor K of the member's patch or index (K - 3 .. K, 2K - 1), so that
         members straddle a block boundary of a code with several logicals per block *)
      let divisors = ref [] and divided = ref [] in
      let rec divs (e : idx) =
        match e with
        | Div (a, Lit k) | Mod (a, Lit k) ->
            if k >= 2 then (
              divisors := k :: !divisors;
              divided := expr_vars a @ !divided);
            divs a
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
            divs a;
            divs b
        | _ -> ()
      in
      divs (fold member.Qec_ast.patch);
      divs (fold member.Qec_ast.logical);
      let straddle =
        List.concat_map
          (fun k -> List.filter (fun x -> x >= 0) [ k - 3; k - 2; k - 1; k; (2 * k) - 1 ])
          (List.sort_uniq compare !divisors)
      in
      (* the straddling values only for the variables under such a divisor: another variable (an
         exponent, a table size) at 1479 would not evaluate *)
      let small = if List.length shape <= 4 then [ 0; 1; 2; 3; 5; 6; 7; 11 ] else [ 1; 2; 3 ] in
      let values_of v = if List.mem v !divided then List.sort_uniq compare (small @ straddle) else small in
      let rec assignments = function
        | [] -> [ [] ]
        | v :: rest ->
            List.concat_map (fun a -> List.map (fun x -> (v, x) :: a) (values_of v)) (assignments rest)
      in
      (* a wide shape: seeded random valuations over the same values instead of every one *)
      let candidates =
        if List.length shape <= 6 then assignments shape
        else begin
          let st = Random.State.make [| 20261005 |] in
          let pick v =
            let vs = values_of v in
            List.nth vs (Random.State.int st (List.length vs))
          in
          List.init 20000 (fun _ -> List.map (fun v -> (v, pick v)) shape)
        end
      in
      (* an instance per size, mask pattern and partition of the members into blocks (members may
         share a block: a code with several logicals per block); the fixed factors' blocks are
         distinct from each other and from the members' *)
      let t_sel = Unix.gettimeofday () in
      let chosen : (int * int list * int list, (string * int) list * int) Hashtbl.t = Hashtbl.create 16 in
      let taken = Hashtbl.create 4 in
      List.iter
        (fun mode ->
          words := mode;
          List.iter
            (fun assign ->
              if literal_size && Hashtbl.mem taken mode then ()
              else
                try
                  let env = env_of assign in
                  let lo = idx_eval env fn.Qec_ast.flo and hi = idx_eval env fn.Qec_ast.fhi in
                  let size = hi - lo in
                  if size >= 1 && (size <= 3 || literal_size) then begin
                    let at v e = idx_eval (fun x -> if x = fn.Qec_ast.fbinder then v else env x) e in
                    (* a family whose members are selected by source cells or records does not read its mask's
                 value (below): where the mask does not evaluate (a bit of a word wider than a machine
                 integer, in a copy with the width pinned) the instance is still taken, one per mode *)
                    let masks =
                      try List.init size (fun i -> at (lo + i) fn.Qec_ast.fmask)
                      with
                      | _
                      when c.Expand_env.mc_sim <> None && (fn.Qec_ast.finput || fn.Qec_ast.frec <> None)
                      ->
                        List.init size (fun i -> if i < mode then 1 else 0)
                    in
                    let mblocks = List.init size (fun i -> at (lo + i) member.Qec_ast.patch) in
                    (* a fixed factor's block: its family and index (blocks of two families never meet) *)
                    let fblocks =
                      List.filter_map
                        (fun (p, (f : Qec_ast.lfactor), _) ->
                          if Expand_operands.is_port f then None else Some (f.Qec_ast.lfam, idx_eval env p))
                        fixed
                    in
                    let mblocks_f = List.map (fun b -> (member.Qec_ast.lfam, b)) mblocks in
                    (* member i's class: the first member on its block *)
                    let partition =
                      List.map
                        (fun b ->
                          let rec first i = function
                            | [] -> i
                            | x :: r -> if x = b then i else first (i + 1) r
                          in
                          first 0 mblocks)
                        mblocks
                    in
                    if
                      List.for_all (fun m -> m = 0 || m = 1) masks
                      && List.length (List.sort_uniq compare fblocks) = List.length fblocks
                      && (not (List.exists (fun b -> List.mem b mblocks_f) fblocks))
                      && not (Hashtbl.mem chosen (size, masks, partition))
                    then begin
                      Hashtbl.replace chosen (size, masks, partition) (assign, mode);
                      Hashtbl.replace taken mode ()
                    end
                  end
                with _ -> ())
            candidates)
        (if literal_size then [ 1; 2; 3; 4 ] else [ 0 ]);
      if Hashtbl.length chosen = 0 then
        obligations :=
          Printf.sprintf "%s: no instance of the family merge was found to simulate (%d shape variables)"
            c.mc_unit (List.length shape)
          :: !obligations;
      if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
        Printf.eprintf
          "[sysc]     family %s: %d candidates, %d shape variables, %d instances chosen in %.1f s\n%!"
          c.mc_unit (List.length candidates) (List.length shape) (Hashtbl.length chosen)
          (Unix.gettimeofday () -. t_sel);
      let t_sim = Unix.gettimeofday () in
      let t_inst = ref 0.0 and t_run = ref 0.0 and n_ops = ref 0 in
      let checked = ref 0 in
      (* an instance whose indices do not evaluate (a power of two at a sampled exponent, a
         product past the machine integer: `Gexpr.Refused`) is not simulated; counted, and an
         obligation when no instance of the family remains *)
      let unevaluated = ref 0 in
      (* every instance is prepared here, in order (its names evaluated: Sysc_lin and Gexpr share memo tables); the
         simulations and comparisons then run in parallel (Work_pool) and are counted in that order.  The first
         instance that fails ends the preparation, as it ends the check. *)
      let t_prep = ref 0.0 and items = ref [] and stopped = ref false in
      Hashtbl.iter
        (fun (size, masks, partition) (assign, mode) ->
          if not !stopped then begin
            words := mode;
            try
              let shared = List.exists2 (fun i cls -> i <> cls) (List.init size Fun.id) partition in
              (* every other variable at a value of its own, so that unrelated addresses differ *)
              let assign = assign @ List.mapi (fun i v -> (v, 1000 * (i + 1))) others in
              let env = env_of assign in
              let rec resolve (e : idx) : idx =
                match e with
                | Arr (t, i) -> ( match fold (resolve i) with Lit k -> Lit (table t k) | j -> Arr (t, j))
                | TableMax (t, b) -> (
                    match fold (resolve b) with
                    | Lit k ->
                        Lit (List.fold_left (fun a i -> max a (table t i)) 0 (List.init (max k 0) Fun.id))
                    | j -> TableMax (t, j))
                | Add (a, b) -> Add (resolve a, resolve b)
                | Sub (a, b) -> Sub (resolve a, resolve b)
                | Mul (a, b) -> Mul (resolve a, resolve b)
                | Div (a, b) -> Div (resolve a, resolve b)
                | Mod (a, b) -> Mod (resolve a, resolve b)
                | Pow (a, b) -> Pow (resolve a, resolve b)
                | e -> e
              in
              let base = List.map (fun (v, x) -> (v, Lit x)) assign in
              let close_sym sub e = fold (resolve (fold (subst_idx sub e))) in
              (* an index whose names all have literal values is evaluated directly (the same natural
           as substituting and folding; a name without a value, a table maximum or an overflow
           takes the symbolic path, which refuses) *)
              let close sub e =
                match
                  try
                    Some
                      (idx_eval
                         (fun x ->
                           match List.assoc_opt x sub with
                           | Some (Lit k) -> k
                           | Some _ -> raise Exit
                           | None -> (
                               match String.index_opt x '[' with
                               | Some i ->
                                   table (String.sub x 0 i)
                                     (int_of_string (String.sub x (i + 1) (String.length x - i - 2)))
                               | None -> raise Exit))
                         e)
                  with _ -> None
                with
                | Some k when k >= 0 -> Lit k
                | _ -> close_sym sub e
              in
              let literal sub e =
                match close sub e with
                | Lit k -> k
                | e -> mismatch "%s: `%s` is not a literal at a family instance" c.mc_unit (pp e)
              in
              (* the guards met while instantiating: id -> negated?, its bands, closed at the instance *)
              let guard_tbl : (int, bool * band list) Hashtbl.t = Hashtbl.create 4 in
              let rec inst sub (p : prog) : (op * (string * int) list) list =
                match p with
                | Guard (bs, b) | GuardNot (bs, b) ->
                    let gid = Hashtbl.length guard_tbl in
                    let bs =
                      match Unit_rewrites.map_idx_prog (close sub) (Guard (bs, Skip)) with
                      | Guard (bs, _) -> bs
                      | _ -> bs
                    in
                    Hashtbl.replace guard_tbl gid ((match p with GuardNot _ -> true | _ -> false), bs);
                    List.map (fun (o, env) -> (o, (guard_name, gid) :: env)) (inst sub b)
                | Skip | Def _ | IDef _ -> []
                | Op o -> (
                    match Unit_rewrites.map_idx_prog (close sub) (Op o) with Op x -> [ (x, []) ] | _ -> [])
                | Seq _ -> List.concat_map (inst sub) (Sysc_ir.items p)
                | For (v, lo, hi, b) ->
                    let lo = literal sub lo and hi = literal sub hi in
                    let defs =
                      fold_prog
                        (fun acc -> function Def (g, _, _) | IDef (g, _, _) -> g :: acc | _ -> acc)
                        [] b
                    in
                    List.concat_map
                      (fun i ->
                        let b =
                          if defs = [] then b
                          else
                            Unit_rewrites.rename_groups
                              (fun g -> if List.mem g defs then Printf.sprintf "%s#%s%d" g v i else g)
                              b
                        in
                        inst ((v, Lit i) :: List.remove_assoc v sub) b)
                      (List.init (max 0 (hi - lo)) (fun k -> lo + k))
                | Call (name, args) when Expand_env.is_dispatch_helper name -> inline_call sub name args
                | Call _ | Cases _ ->
                    mismatch "%s: the rounds of a family merge contain a call or a case" c.mc_unit
              (* a representative helper's call, by its own semantics: the alternative the (literal)
           selector names, its formals bound to the arguments; an argument `rv_base_g + x` names
           cell x of the caller's group g (the check qubit, a workspace, a port block).  The helper
           itself is checked against the declared rows by `check_dispatch`. *)
              and inline_call sub name args =
                let u =
                  match Hashtbl.find_opt Expand_env.dispatch_units name with
                  | Some u -> u
                  | None -> mismatch "%s: the helper `%s` is not available to C2" c.mc_unit name
                in
                let bind =
                  try List.combine u.uformals args
                  with Invalid_argument _ ->
                    mismatch "%s: a call of `%s` with the wrong arity" c.mc_unit name
                in
                let sel = literal sub (List.assoc "sel" bind) in
                let arm =
                  match u.ubody with
                  | Cases (Var "sel", arms) -> (
                      match List.assoc_opt sel arms with
                      | Some b -> b
                      | None -> mismatch "%s: `%s` has no alternative %d" c.mc_unit name sel)
                  | _ -> mismatch "%s: `%s` is not a dispatch on its selector" c.mc_unit name
                in
                let formals = List.remove_assoc "sel" bind in
                (* an operand written `formal + literal` (every operand of a ladder arm): the formal's
             argument is resolved once per call, to a literal cell or to a cell of a group, and
             each gate only adds its literal.  The same qubit as the general path below, which
             substituted, folded and re-read the whole index for every gate of every arm. *)
                let resolved : (string, [ `Cell of int | `Group of string * int ] option) Hashtbl.t =
                  Hashtbl.create 4
                in
                let resolve_formal (f : string) =
                  match Hashtbl.find_opt resolved f with
                  | Some r -> r
                  | None ->
                      let r =
                        match List.assoc_opt f formals with
                        | None -> None
                        | Some arg -> (
                            let e = fold arg in
                            match List.filter Expand_env.is_base_var (expr_vars e) with
                            | [] -> ( match close sub e with Lit k -> Some (`Cell k) | _ -> None)
                            | [ bv ] -> (
                                let x = fold (subst_idx [ (bv, Lit 0) ] e) in
                                if
                                  Linear_facts.fsub (Linear_bounds.form_of e) (Linear_bounds.form_of x)
                                  <> ([ (bv, 1) ], 0)
                                then None
                                else
                                  match close sub x with
                                  | Lit k -> Some (`Group (Expand_env.group_of_base_var bv, k))
                                  | _ -> None)
                            | _ -> None)
                      in
                      Hashtbl.replace resolved f r;
                      r
                in
                let fast (q : qubit) : qubit option =
                  let split (e : idx) =
                    match e with
                    | Var f -> Some (f, 0)
                    | Add (Var f, Lit k) | Add (Lit k, Var f) -> Some (f, k)
                    | _ -> None
                  in
                  match q with
                  | QD e | QP e -> (
                      match split e with
                      | Some (f, k) when k >= 0 -> (
                          match resolve_formal f with
                          | Some (`Cell b) ->
                              Some (match q with QD _ -> QD (Lit (b + k)) | _ -> QP (Lit (b + k)))
                          | Some (`Group (g, b)) -> Some (QG (g, Lit (b + k)))
                          | None -> None)
                      | _ -> None)
                  | _ -> None
                in
                let qubit (q : qubit) : qubit =
                  match fast q with
                  | Some r -> r
                  | None -> (
                      let e =
                        match q with
                        | QD e | QP e -> fold (subst_idx formals e)
                        | _ -> mismatch "%s: `%s` names a group of its own" c.mc_unit name
                      in
                      match List.filter Expand_env.is_base_var (expr_vars e) with
                      | [] -> ( match q with QD _ -> QD (close sub e) | _ -> QP (close sub e))
                      | [ bv ] ->
                          let x = fold (subst_idx [ (bv, Lit 0) ] e) in
                          if
                            Linear_facts.fsub (Linear_bounds.form_of e) (Linear_bounds.form_of x)
                            <> ([ (bv, 1) ], 0)
                          then
                            mismatch "%s: `%s` names a cell of a group not as base + offset" c.mc_unit (pp e);
                          QG (Expand_env.group_of_base_var bv, close sub x)
                      | _ -> mismatch "%s: `%s` names two groups" c.mc_unit (pp e))
                in
                List.concat_map
                  (function
                    | Op (G1 (g, q)) -> [ (G1 (g, qubit q), []) ]
                    | Op (G2 (g, a, b)) -> [ (G2 (g, qubit a, qubit b), []) ]
                    | Op (Frame _) -> []
                    | o ->
                        mismatch "%s: `%s` holds an operation C2 does not inline: %s" c.mc_unit name
                          (String.concat "; " (Sysc_ir.prog_lines "" o)))
                  (Sysc_ir.items arm)
              in
              let q_close = function
                | QD e -> QD (close base e)
                | QG (g, e) -> QG (g, close base e)
                | QA e -> QA (close base e)
                | QP e -> QP (close base e)
              in
              let helper = q_close c.mc_helper in
              let t0 = Unix.gettimeofday () in
              let ops = inst base emitted @ [ (Meas (Sys_ast.BZ, helper, BI ("split", Lit 0, Lit 1)), []) ] in
              t_inst := !t_inst +. (Unix.gettimeofday () -. t0);
              n_ops := !n_ops + List.length ops;
              let key env q = raw_key env q in
              let port_keys = Hashtbl.create 64 in
              List.iter
                (List.iter (fun (q, _) ->
                     match q with QG _ -> Hashtbl.replace port_keys (raw_key [] (q_close q)) () | _ -> ()))
                fixed_sites;
              let is_data k = (String.length k > 2 && String.sub k 0 2 = "d:") || Hashtbl.mem port_keys k in
              (* the declared product at this instance: the fixed factors, then the present members *)
              let lo = idx_eval env fn.Qec_ast.flo in
              (* a source cell reads a value of this instance: any value (the circuit must be right
           for every host input), fixed per instance mode like a source table's *)
              let source k = Hashtbl.hash (k, !words) land 1 = 1 in
              (* `mask=input`: member i is present when its source cell reads 1, the very bit the
           emitted guard reads (the same key as the simulator's), not the mask's value *)
              let masks =
                match fn.Qec_ast.frec with
                | Some frec ->
                    List.init size (fun i ->
                        let sub = (fn.Qec_ast.fbinder, Lit (lo + i)) :: base in
                        let cell = literal sub (Add (frec, Sub (Var fn.Qec_ast.fbinder, fn.Qec_ast.flo))) in
                        if source (bkey [] (BQ (Rec, Lit cell, Lit 1))) then 1 else 0)
                | None -> (
                    if not fn.Qec_ast.finput then masks
                    else
                      match fn.Qec_ast.fsrc with
                      | None -> mismatch "%s: a `mask=input` family names no source cell" c.mc_unit
                      | Some fsrc ->
                          List.init size (fun i ->
                              let sub = (fn.Qec_ast.fbinder, Lit (lo + i)) :: base in
                              let cell =
                                literal sub (Add (fsrc, Sub (Var fn.Qec_ast.fbinder, fn.Qec_ast.flo)))
                              in
                              if source (bkey [] (BS (Qppm_ast.C, Lit cell))) then 1 else 0))
              in
              let rows =
                List.mapi
                  (fun i ((_, f, j), sites) ->
                    ( Expand_operands.factor_row codes.(i) f.Qec_ast.lkind j,
                      List.map (fun (q, p) -> (raw_key [] (q_close q), p)) sites ))
                  (List.combine fixed fixed_sites)
                @ List.concat
                    (List.mapi
                       (fun i mask ->
                         if mask = 0 then []
                         else begin
                           let sub = (fn.Qec_ast.fbinder, Lit (lo + i)) :: base in
                           let patch = literal sub member.Qec_ast.patch
                           and j = literal sub member.Qec_ast.logical in
                           let row = Expand_operands.factor_row mcode member.Qec_ast.lkind j in
                           let fbase = literal sub family_base in
                           [
                             ( row,
                               List.map
                                 (fun (q, p) ->
                                   ("d:" ^ Polynomial_forms.canon_key (Lit (fbase + (patch * n) + q)), p))
                                 row.Code.sites );
                           ]
                         end)
                       masks)
              in
              let mul p q =
                match (p, q) with
                | Code.PX, Code.PZ -> (Some Code.PY, 3)
                | Code.PZ, Code.PX -> (Some Code.PY, 1)
                | Code.PX, Code.PY -> (Some Code.PZ, 1)
                | Code.PY, Code.PX -> (Some Code.PZ, 3)
                | Code.PY, Code.PZ -> (Some Code.PX, 1)
                | Code.PZ, Code.PY -> (Some Code.PX, 3)
                | _ -> (None, 0)
              in
              let t_obs = Unix.gettimeofday () in
              let obs, phase =
                List.fold_left
                  (fun (acc, ph) ((row : Code.oper), sites) ->
                    List.fold_left
                      (fun (acc, ph) (k, p) ->
                        match List.assoc_opt k acc with
                        | None -> (acc @ [ (k, p) ], ph)
                        | Some p0 ->
                            let r, dph = mul p0 p in
                            let acc = List.remove_assoc k acc in
                            ((match r with Some r -> acc @ [ (k, r) ] | None -> acc), ph + dph))
                      (acc, ph + if row.Code.negative then 2 else 0)
                      sites)
                  ([], 0) rows
              in
              if phase mod 2 = 0 then begin
                let what =
                  Printf.sprintf "%s family merge as emitted (%d members, mask %s)" c.mc_unit size
                    (String.concat "" (List.map string_of_int masks))
                in
                let t1 = Unix.gettimeofday () in
                let plan =
                  prepare ~key ~is_data ~plus:[ helper ] ~source
                    ~guards:(fun k -> snd (Hashtbl.find guard_tbl k))
                    ~negated:(fun k -> fst (Hashtbl.find guard_tbl k))
                    ~recycle:true ops
                in
                t_prep := !t_prep +. (Unix.gettimeofday () -. t1);
                let s, plo = c.mc_parity in
                let r = c.mc_rounds in
                (* the last check pair's records: a key that does not evaluate fails where its read did *)
                let last_key j =
                  try
                    Ok
                      ("c:"
                      ^ Polynomial_forms.canon_key
                          (close ((s, Lit (r - 1)) :: base) (Add (plo, Lit ((2 * (r - 1)) + j)))))
                  with e -> Error e
                in
                let negative = phase mod 4 = 2 in
                items :=
                  `Run (what, plan, [| last_key 0; last_key 1 |], obs, negative, shared, t1 -. t_obs)
                  :: !items
              end
            with
            | Gexpr.Refused _ -> items := `Refused :: !items
            | e ->
                stopped := true;
                items := `Fail e :: !items
          end)
        chosen;
      let items = List.rev !items in
      let results =
        Work_pool.map_results
          (function
            | `Run (what, plan, lasts, obs, negative, _, _) ->
                let t1 = Unix.gettimeofday () in
                let sim = run plan in
                let t2 = Unix.gettimeofday () in
                let last j =
                  match lasts.(j) with
                  | Error e -> raise e
                  | Ok k -> (
                      match Hashtbl.find_opt sim.outs k with
                      | Some o -> o
                      | None -> mismatch "%s: the last check pair is not written" what)
                in
                let outcome = T.axor (last 0) (last 1) in
                if obs = [] then begin
                  if outcome <> T.aconst negative then
                    mismatch "%s: the product is the identity but the outcome is not constant" what
                end
                else against ~what sim obs negative outcome;
                (t2 -. t1, Unix.gettimeofday () -. t2)
            | `Refused | `Fail _ -> (0.0, 0.0))
          items
      in
      List.iter2
        (fun item res ->
          match (item, res) with
          | `Refused, _ | `Run _, Error (Gexpr.Refused _) -> incr unevaluated
          | `Fail e, _ | `Run _, Error e -> raise e
          | `Run (_, _, _, obs, _, shared, built), Ok (simulated, compared) ->
              t_run := !t_run +. simulated +. compared;
              if c2_trace then
                Printf.eprintf
                  "[c2 fam] %s: observable %d sites, built in %.1f s; simulated in %.1f s; compared in %.1f s\n\
                   %!"
                  c.mc_unit (List.length obs) built simulated compared;
              incr checked;
              if shared then incr shared_instances)
        items results;
      if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
        Printf.eprintf
          "[sysc]     family %s: %d instances simulated in %.1f s (instantiation %.1f s, %d operations; \
           preparation %.1f s; simulation and comparison %.1f s on %d domains)\n\
           %!"
          c.mc_unit !checked
          (Unix.gettimeofday () -. t_sim)
          !t_inst !n_ops !t_prep !t_run Work_pool.jobs;
      if !checked = 0 && !unevaluated > 0 then
        obligations :=
          Printf.sprintf
            "%s: none of the %d chosen instances of the family merge could be evaluated (an index past the \
             machine integer at the sampled values)"
            c.mc_unit !unevaluated
          :: !obligations;
      !checked

let reset () =
  shared_instances := 0;
  truncated_families := 0;
  contacts_read := 0
