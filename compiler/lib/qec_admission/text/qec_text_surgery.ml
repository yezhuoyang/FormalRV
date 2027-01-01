(* The .qec reader: the declaration of a surgery, its parts and its symmetries. *)

open Qec_ast
module P = Qppm_parse
open Qec_text_operands

let part_row t =
  match words t with
  | "init" :: "|0>" :: [ b ] ->
      let lo, hi = nat_band "a" b in
      PrInit (lo, hi)
  | "new" :: rest ->
      let neg, rest = match rest with "-" :: r -> (true, r) | r -> (false, r) in
      let site = ref None and anc = ref [] in
      List.iter
        (fun w ->
          List.iter
            (fun (l, c) ->
              if prefix "a." c then (
                if l <> Qppm_ast.X then bad "a new check acts on its ancilla qubits by X";
                anc := nat (drop 2 c) :: !anc)
              else (
                if !site <> None then bad "a new check has at most one data site";
                site := Some (l, nat c)))
            (letter_groups w))
        rest;
      PrNew (neg, !site, List.rev !anc)
  | "flux" :: rest ->
      PrFlux
        (List.concat_map
           (fun w ->
             List.map
               (fun (l, c) ->
                 if l <> Qppm_ast.Z || not (prefix "a." c) then
                   bad "a flux check acts on part ancilla qubits by Z";
                 nat (drop 2 c))
               (letter_groups w))
           rest)
  | [ "deform"; i; z ] -> (
      match letter_groups z with
      | [ (Qppm_ast.Z, c) ] when prefix "a." c -> PrDeform (nat i, nat (drop 2 c))
      | _ -> bad "expected `deform i Z[a.k]`")
  | g :: rest when prefix "gives[" g ->
      let lhs, rhs = pair " = " (String.concat " " rest) in
      let neg, lhs = if prefix "-" lhs then (true, drop 1 lhs) else (false, lhs) in
      let ops = List.map (fun (l, c) -> (l, nat c)) (letter_groups (trim lhs)) in
      let news, bases =
        match split " base " rhs with
        | [ n ] -> (n, "")
        | [ n; b ] -> (n, b)
        | _ -> bad "one `base` list at most"
      in
      PrGives (indexed "gives" g, neg, ops, List.map (indexed "new") (words news), List.map nat (words bases))
  | "by" :: op :: bits ->
      PrBy (List.map (fun (l, c) -> (l, nat c)) (letter_groups op), List.map (indexed "a") bits)
  | [ "read"; "Z"; b ] ->
      let lo, hi = nat_band "a" b in
      PrRead (lo, hi)
  | _ -> bad ("unsupported part row `" ^ t ^ "`")

let system_row t =
  match words t with
  | [ "slot"; r; part ] ->
      let lo, hi =
        match split ".." r with
        | [ a ] -> (nat a, nat a + 1)
        | [ a; b ] -> (nat a, nat b)
        | _ -> bad "expected `slot lo[..hi] PART`"
      in
      if hi <= lo then bad "an empty slot range";
      SrSlot (lo, hi, identifier part)
  | g :: rest when prefix "product[" g ->
      SrProduct
        ( indexed "product" g,
          List.map
            (fun w ->
              let s, r = dotted w in
              (s, indexed "gives" r))
            rest )
  | g :: rest when prefix "bridge[" g ->
      SrBridge
        ( indexed "bridge" g,
          List.map
            (fun w ->
              let s, r = dotted w in
              (s, indexed "new" r))
            rest )
  | g :: rest when prefix "flux[" g ->
      let o = indexed "flux" g in
      let ancs =
        List.filter_map
          (fun w ->
            if prefix "bridge[" w then None
            else
              let s, r = dotted w in
              if s <> o then bad "a flux row names the part ancilla of its own slot only"
              else Some (indexed "a" r))
          rest
      in
      SrFlux
        ( o,
          ancs,
          List.filter_map (fun w -> if prefix "bridge[" w then Some (indexed "bridge" w) else None) rest )
  | "by" :: op :: bits ->
      let ops =
        List.map
          (fun (l, c) ->
            let s, r = dotted c in
            (s, l, nat r))
          (letter_groups op)
      in
      SrBy
        ( ops,
          List.map
            (fun w ->
              if prefix "bridge[" w then SbBridge (indexed "bridge" w)
              else
                let s, r = dotted w in
                SbAnc (s, indexed "a" r))
            bits )
  | _ -> bad ("unsupported system row `" ^ t ^ "`")

(* A `part` or `system` block of the codes section: its header line and its deeper rows. A row
   `ALL s < m . ROW` is a family : the seed row and its images under the declared
   symmetry, s = 0 .. m - 1, in order; the reader expands it, so the declaration holds literal rows. *)
let surgery_decl ?(syms : code_symmetry list = []) (hdr : string) (rows : string list) : surgery_decl =
  if not (P.ends_with ":" hdr) then bad "a part/system header ends with `:`";
  let hdr = String.sub hdr 0 (String.length hdr - 1) in
  let sym name =
    match List.find_opt (fun y -> y.yname = name) syms with
    | Some y -> y
    | None -> bad ("undeclared symmetry `" ^ name ^ "` (declare it before the part)")
  in
  let family m expand parse rows =
    List.concat_map
      (fun t ->
        let t = trim t in
        if prefix "ALL s < " t then begin
          let n, row = pair " . " (drop 8 t) in
          if nat n <> m then bad ("a family runs over s < " ^ string_of_int m ^ ", the symmetry's order");
          let seed = parse row in
          List.init m (fun s -> expand seed s)
        end
        else [ parse t ])
      rows
  in
  let no_family rows =
    List.iter
      (fun t ->
        if prefix "ALL s < " (trim t) then bad "a family row needs `symmetry=NAME cyclic=..` in its header")
      rows
  in
  match words hdr with
  | "part" :: name :: "on" :: code :: s :: a :: k :: extra
    when prefix "sites=" s && prefix "ancilla=" a && prefix "cokernel=" k ->
      let pfamily, prows =
        match extra with
        | [] ->
            no_family rows;
            (None, List.map part_row rows)
        | [ y; c ] when prefix "symmetry=" y && prefix "cyclic=" c ->
            let y = sym (identifier (drop 9 y)) in
            let a_cyc, g_cyc =
              match String.split_on_char ',' (drop 7 c) with
              | [ x; z ] -> (nat x, nat z)
              | _ -> bad "expected `cyclic=A,G`"
            in
            if a_cyc mod y.yorder <> 0 || g_cyc mod y.yorder <> 0 then
              bad "cyclic bounds are whole blocks of the symmetry's order";
            ( Some (y.yname, a_cyc, g_cyc),
              family y.yorder (expand_part_row ~m:y.yorder ~c:y.ystride ~a_cyc ~g_cyc) part_row rows )
        | _ -> bad ("unsupported part header `" ^ hdr ^ "`")
      in
      SPart
        {
          pname = identifier name;
          pcode = identifier code;
          psites = nat (drop 6 s);
          pancilla = nat (drop 8 a);
          pcokernel = nat (drop 9 k);
          prows;
          pfamily;
        }
  | "system" :: name :: m :: b :: extra when prefix "measures=" m && prefix "bridges=" b ->
      let sfamily, srows =
        match extra with
        | [] ->
            no_family rows;
            (None, List.map system_row rows)
        | [ y; c ] when prefix "symmetry=" y && prefix "cyclic=" c ->
            let y = sym (identifier (drop 9 y)) in
            let g_cyc = nat (drop 7 c) in
            if g_cyc mod y.yorder <> 0 then bad "cyclic bounds are whole blocks of the symmetry's order";
            (Some (y.yname, g_cyc), family y.yorder (expand_system_row ~m:y.yorder ~g_cyc) system_row rows)
        | _ -> bad ("unsupported system header `" ^ hdr ^ "`")
      in
      SSystem
        { sname = identifier name; smeasures = nat (drop 9 m); sbridges = nat (drop 8 b); srows; sfamily }
  | [ "cat"; name; "on"; code; w; m ] when prefix "weight=" w && prefix "verify=" m ->
      (* rows `gives[g] L[l].. = [-] P[q]..` *)
      let row t =
        match words t with
        | g :: logical :: "=" :: rest when prefix "gives[" g ->
            let neg, physical =
              match rest with
              | [ "-"; p ] -> (true, p)
              | [ p ] -> (false, p)
              | _ -> bad "expected `gives[g] L[l].. = [-] P[q]..`"
            in
            {
              cgindex = indexed "gives" g;
              cglogical = List.map (fun (l, c) -> (l, nat c)) (letter_groups logical);
              cgnegative = neg;
              cgphysical = List.map (fun (l, c) -> (l, nat c)) (letter_groups physical);
            }
        | _ -> bad ("unsupported cat row `" ^ t ^ "`")
      in
      no_family rows;
      let cweight = nat (drop 7 w) and cverify = nat (drop 7 m) in
      if cweight < 1 then bad "a cat state has weight at least 1";
      SCat { cname = identifier name; ccode = identifier code; cweight; cverify; crows = List.map row rows }
  | _ -> bad ("unsupported part/system header `" ^ hdr ^ "`")

(* `symmetry NAME of CODE shift=m labels=c` *)
let symmetry_decl (t : string) : surgery_decl =
  match words t with
  | [ "symmetry"; name; "of"; code; m; c ] when prefix "shift=" m && prefix "labels=" c ->
      let yorder = nat (drop 6 m) and ystride = nat (drop 7 c) in
      if yorder < 2 || ystride < 1 then bad "a symmetry has order >= 2 and stride >= 1";
      SSym { yname = identifier name; ycode = identifier code; yorder; ystride }
  | _ -> bad ("expected `symmetry NAME of CODE shift=m labels=c`, got `" ^ t ^ "`")
