(* Build step of the resource VM: prints the module Vm_source_id, the SHA-1 of each VM source file
   given on the command line (the bytes the binary is built from), one `let <name> = "<hex>"` each.
   Run by the dune rule with the OCaml toplevel; standard library only. *)
let sha1 (s : string) : string =
  let m = 0xFFFFFFFF in
  let rol x n = ((x lsl n) lor (x lsr (32 - n))) land m in
  let len = String.length s in
  let padded = (len + 8) / 64 * 64 + 64 in
  let b = Bytes.make padded (Char.chr 0) in
  Bytes.blit_string s 0 b 0 len;
  Bytes.set b len (Char.chr 0x80);
  let bits = len * 8 in
  for i = 0 to 7 do
    Bytes.set b (padded - 1 - i) (Char.chr ((bits lsr (8 * i)) land 0xFF))
  done;
  let h = [| 0x67452301; 0xEFCDAB89; 0x98BADCFE; 0x10325476; 0xC3D2E1F0 |] in
  let w = Array.make 80 0 in
  for blk = 0 to padded / 64 - 1 do
    for t = 0 to 15 do
      let o = blk * 64 + t * 4 in
      let c k = Char.code (Bytes.get b (o + k)) in
      w.(t) <- (c 0 lsl 24) lor (c 1 lsl 16) lor (c 2 lsl 8) lor c 3
    done;
    for t = 16 to 79 do
      w.(t) <- rol (w.(t - 3) lxor w.(t - 8) lxor w.(t - 14) lxor w.(t - 16)) 1
    done;
    let a = ref h.(0) and bb = ref h.(1) and c = ref h.(2) and d = ref h.(3) and e = ref h.(4) in
    for t = 0 to 79 do
      let f, k =
        if t < 20 then (!bb land !c) lor ((lnot !bb) land m land !d), 0x5A827999
        else if t < 40 then !bb lxor !c lxor !d, 0x6ED9EBA1
        else if t < 60 then (!bb land !c) lor (!bb land !d) lor (!c land !d), 0x8F1BBCDC
        else !bb lxor !c lxor !d, 0xCA62C1D6 in
      let tmp = (rol !a 5 + f + !e + k + w.(t)) land m in
      e := !d; d := !c; c := rol !bb 30; bb := !a; a := tmp
    done;
    h.(0) <- (h.(0) + !a) land m; h.(1) <- (h.(1) + !bb) land m; h.(2) <- (h.(2) + !c) land m;
    h.(3) <- (h.(3) + !d) land m; h.(4) <- (h.(4) + !e) land m
  done;
  String.concat "" (Array.to_list (Array.map (Printf.sprintf "%08x") h))

let () =
  for i = 1 to Array.length Sys.argv - 1 do
    let path = Sys.argv.(i) in
    let c = open_in_bin path in
    let s = really_input_string c (in_channel_length c) in
    close_in c;
    Printf.printf "let %s = \"%s\"\n" (Filename.remove_extension (Filename.basename path)) (sha1 s)
  done
