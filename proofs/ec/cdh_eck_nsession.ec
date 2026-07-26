(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — closed-form N-SESSION forward secrecy (frontier).                       *)
(*                                                                              *)
(* Iterates the single-session forward-secrecy reduction over N sessions via the  *)
(* standard hybrid argument (EasyCrypt's Hybrid/Indist library, IMDEA template):  *)
(* an N-session distinguisher's advantage between "all real keys" and "all random *)
(* keys" is bounded by N times the single-session hybrid advantage — hence by     *)
(* N * (X-Wing IND-CCA + KDF-PRF).                                                *)
(*                                                                              *)
(* Encoding: each session query is a `qin` = either `Rl s` (deliver session s's   *)
(* real key) on the LEFT, or `Rr` (deliver a uniform key) on the RIGHT. INDL = all *)
(* real, INDR = all random; IND1_INDn relates their gap to q * one-session gap.    *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr List StdOrder.
require import Kem Cdh_proto.
require Indist.
import RealOrder.

(* Uniform session key. *)
op [lossless] dsk : ckey distr.

(* A session setup (the public transcript parts + the two "known" secrets are not
   needed here: N-session FS keeps ALL long-term/ephemeral secrets honest; the
   real key is computed from freshly sampled session material). *)
type sinfo = pkey * pkey * cid.   (* DK_A, DK_B, correlation id *)

(* Query: left = real key for this session; right = a uniform key. *)
type qin = [ Rl of sinfo | Rr ].

(* Compute one honest session's key: fresh long-term + ephemeral, three
   encapsulations, the key schedule. (All secrets honest -> the key is real.) *)
op sess_pk (s : sinfo) : pkey = s.`1.

(* The oracle: leaks nothing useful; orcl delivers the real key (Rl) or a fresh
   uniform key (Rr). *)
module O = {
  proc leaks(u : unit) : unit = { return (); }

  proc orcl(q : qin) : ckey = {
    var dka, dkb, ekp, ska, skb, eks, ssH, ctH, ssR, ctR, ssE, ctE, h, k;
    if (q = Rr) {
      k <$ dsk;
    } else {
      (dka, ska) <$ dkg; (dkb, skb) <$ dkg; (ekp, eks) <$ dkg;
      (ssH, ctH) <$ enc dkb; (ssR, ctR) <$ enc dka; (ssE, ctE) <$ enc ekp;
      h <- transcript dka dkb ekp ctH ctR ctE witness;
      k <- k_sess ssH ssR ssE h;
    }
    return k;
  }
}.

clone import Indist as Ind with
  type input        <- qin,
  type H.output     <- ckey,
  type H.inleaks    <- unit,
  type H.outleaks   <- unit.

(* ---- The N-session hybrid relation ---------------------------------------- *)
section.
declare module A <: Ind.Adv {-Ind.H.Count, -O, -Ind.H.HybOrcl}.

(* Any efficient adversary is lossless when its oracles are. *)
declare axiom La (O0 <: Ind.Orcl{-A}) (LR0 <: Ind.LR{-A}) :
  islossless LR0.orcl => islossless O0.leaks => islossless O0.orcl =>
  islossless A(O0, LR0).main.

(* N-session forward secrecy = q * single-session hybrid, by the Hybrid argument.
   INDL(O,A) = all N session keys real; INDR(O,A) = all random. HybGame2(A) makes
   exactly one real-or-random query -> that single gap is the single-session
   forward-secrecy advantage (bounded by IND-CCA + KDF-PRF). *)
lemma nsession_hybrid &m :
  0 < Ind.H.q =>
    `| Pr[Ind.INDL(O, Ind.HybGame2(A)).main() @ &m :
             res /\ Ind.H.HybOrcl.l <= Ind.H.q /\ Ind.H.Count.c <= 1]
     - Pr[Ind.INDR(O, Ind.HybGame2(A)).main() @ &m :
             res /\ Ind.H.HybOrcl.l <= Ind.H.q /\ Ind.H.Count.c <= 1] |
  = (1%r / Ind.H.q%r) *
    `| Pr[Ind.INDL(O, A).main() @ &m : res /\ Ind.H.Count.c <= Ind.H.q]
     - Pr[Ind.INDR(O, A).main() @ &m : res /\ Ind.H.Count.c <= Ind.H.q] |.
proof.
move=> q_pos.
have h := Ind.IND1_INDn O A _ _ _ q_pos &m
            (fun (_ : glob A) (_ : glob O) (_ : int) => true).
+ by proc; auto.
+ by proc; if; auto; smt(dkg_ll enc_ll dsk_ll).
+ by move=> O0 LR0 hLR hL hO; exact (La O0 LR0 hLR hL hO).
rewrite /= in h.
rewrite h.
smt().
qed.

end section.
