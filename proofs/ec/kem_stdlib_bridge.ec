(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* Peer-trust bridge: our KEM instantiates the EasyCrypt STANDARD-LIBRARY KEM.     *)
(*                                                                              *)
(* Our kem.ec is deliberately OPERATOR-style (dkg/enc as distributions, dec as a   *)
(* function) — the article §4.2 chose this so the protocol reductions compute with  *)
(* KEM terms directly and the deniability byequivs stay exact.  The community's      *)
(* reference games live in the module/procedure-style stdlib theory                 *)
(* `KeyEncapsulationMechanisms` (Scheme = keygen/encaps/decaps procs).              *)
(*                                                                              *)
(* Rather than rewrite 20+ files against the stdlib style (a refactor against the    *)
(* grain, and its MAC is only EUF-CMA where our auth/deniability need SUF + MAC       *)
(* determinism), we BRIDGE: adapt our operator KEM to the stdlib `Scheme` interface   *)
(* and certify it against the stdlib's own CORRECTNESS game.  This shows a reviewer   *)
(* that our KEM meets the recognized interface and correctness notion — peer trust    *)
(* without the refactor.  The stdlib also carries IND-CPA/CCA and a MALBIND binding   *)
(* theory that parallel our CCA_ROR and MAL_BIND_K_CT (see README note).            *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem.
require KeyEncapsulationMechanisms.

(* Instantiate the stdlib KEM theory over OUR concrete KEM types. *)
clone import KeyEncapsulationMechanisms as StdKEM with
  type pk_t   <- pkey,
  type sk_t   <- skey,
  type key_t  <- key,
  type ctxt_t <- ciphertext.

(* Adapt our operator KEM to the stdlib procedure-style `Scheme` interface:
   keygen/encaps sample our distributions; decaps applies our decap function. *)
module KemScheme : StdKEM.Scheme = {
  proc keygen() : pkey * skey = { var ks; ks <$ dkg; return ks; }
  proc encaps(pk : pkey) : key * ciphertext = { var kc; kc <$ enc pk; return kc; }
  proc decaps(sk : skey, c : ciphertext) : key option = { return dec sk c; }
}.

(* Certification: our KEM satisfies the stdlib CORRECTNESS game — every honest
   encapsulation decapsulates back to the same key.  Follows from our perfect
   correctness axiom (kem.ec).  This ties our operator KEM to the recognized notion. *)
lemma kemscheme_correct : hoare [ StdKEM.Correctness(KemScheme).main : true ==> res ].
proof. proc; inline *; auto; smt(correctness). qed.

(* ---- Security-game correspondence: our CCA_ROR IS the stdlib IND-CCA ---------- *)
(* Instantiate the stdlib IND sub-theory: the uniform key distribution is ours. *)
clone import StdKEM.IND as StdIND with
  op dkeym <- (fun (_ : pkey) => dkey).

(* Our real-or-random CCA distinguisher, presented as a stdlib IND-CCA adversary.
   The oracle signatures are IDENTICAL (decaps : ctxt -> key option), so our
   adversary runs directly against the stdlib decapsulation oracle; only the two
   challenge arguments (key, ciphertext) swap order between the interfaces. *)
module AdvBridge (A : Kem.CCA_Adv) (O : StdKEM.Oracles_CCA) = {
  proc distinguish(pk : pkey, k : key, c : ciphertext) : bool = {
    var b;
    b <@ A(O).guess(pk, c, k);
    return b;
  }
}.

(* real branch: our CCA_ROR.real = stdlib IND_CCA_P with the provided bit false
   (the adversary sees the genuine encapsulated key). *)
equiv ror_real_std (A <: Kem.CCA_Adv{-Kem.CCA_ROR, -StdKEM.O_CCA2_Default}) :
  Kem.CCA_ROR(A).real
  ~ StdIND.IND_CCA_P(KemScheme, StdKEM.O_CCA2_Default, AdvBridge(A)).main :
  ={glob A} /\ !b{2} ==> ={res}.
proof.
proc; inline *; wp.
call (_:    Kem.CCA_ROR.sk{1} = StdKEM.O_CCA2_Default.sk{2}
         /\ Kem.CCA_ROR.cs{1} = StdKEM.O_CCA2_Default.c'{2}).
+ proc; inline *; auto=> />; smt().
wp; rnd{2}; auto=> />; smt(dkey_ll).
qed.

(* ideal branch: our CCA_ROR.ideal = stdlib IND_CCA_P with the provided bit true
   (the adversary sees an independent uniform key). *)
equiv ror_ideal_std (A <: Kem.CCA_Adv{-Kem.CCA_ROR, -StdKEM.O_CCA2_Default}) :
  Kem.CCA_ROR(A).ideal
  ~ StdIND.IND_CCA_P(KemScheme, StdKEM.O_CCA2_Default, AdvBridge(A)).main :
  ={glob A} /\ b{2} ==> ={res}.
proof.
proc; inline *; wp.
call (_:    Kem.CCA_ROR.sk{1} = StdKEM.O_CCA2_Default.sk{2}
         /\ Kem.CCA_ROR.cs{1} = StdKEM.O_CCA2_Default.c'{2}).
+ proc; inline *; auto=> />; smt().
auto=> />.
qed.

(* Our KEM's IND-CCA advantage EQUALS the stdlib IND-CCA advantage of the bridged
   adversary.  So the abstract game we reduce forward secrecy to in kem.ec is,
   provably, the recognized EasyCrypt-stdlib IND-CCA game — not a bespoke one. *)
lemma cca_ror_is_stdlib &m (A <: Kem.CCA_Adv{-Kem.CCA_ROR, -StdKEM.O_CCA2_Default}) :
  `| Pr[Kem.CCA_ROR(A).real()  @ &m : res]
   - Pr[Kem.CCA_ROR(A).ideal() @ &m : res] |
  = `| Pr[StdIND.IND_CCA_P(KemScheme, StdKEM.O_CCA2_Default, AdvBridge(A)).main(false) @ &m : res]
     - Pr[StdIND.IND_CCA_P(KemScheme, StdKEM.O_CCA2_Default, AdvBridge(A)).main(true)  @ &m : res] |.
proof.
have hr : Pr[Kem.CCA_ROR(A).real() @ &m : res]
        = Pr[StdIND.IND_CCA_P(KemScheme, StdKEM.O_CCA2_Default, AdvBridge(A)).main(false) @ &m : res]
  by byequiv (ror_real_std A).
have hi : Pr[Kem.CCA_ROR(A).ideal() @ &m : res]
        = Pr[StdIND.IND_CCA_P(KemScheme, StdKEM.O_CCA2_Default, AdvBridge(A)).main(true) @ &m : res]
  by byequiv (ror_ideal_std A).
by rewrite hr hi.
qed.
