(** * The preemption attack: statements for all runs

    preemption.v shows the attack and the two repairs on two runs.  This file
    proves, for all runs under the trailing pricing rule:

    - the attack, for any number of participants and resources
      ([attack_not_covered]);
    - the billing repair, for a market with one resource ([repair_covers]),
      and the pricing repair as a corollary ([tuned_covers]).

    Nothing in this file is admitted.                                        *)

From stdpp Require Import gmap.
From MarketModels Require Import spot_market preemption.
Local Open Scope nat_scope.

(* (technical) let Rocq work out the participant type of a resource state *)
Local Arguments Unused {_}.
Local Arguments Starting {_} _.
Local Arguments Used {_} _.
Local Arguments user_of {_} _.

Section market.

Context {participant resource : Type} `{Countable resource} `{Countable participant}.

Notation state := (l2_state participant resource).
Notation alloc q := (l2_allocation participant resource q).
Notation price q := (l2_price participant resource q).
Notation announced q := (l2_incoming_price participant resource q).
Notation bids q := (l2_bid_map participant resource q).
Notation bid := (bid participant).


(* a has no resource *)
Definition holds_nothing (al : gmap resource (resource_state participant))
    (a : participant) : Prop :=
  ∀ r s, al !! r = Some s → user_of s ≠ Some a.


(** ** One step, for any pricing rule *)

Lemma before_buying_lookup q q' r s :
  before_buying q q' !! r = Some s →
  s = Unused ∨
  ∃ s0 a, alloc q !! r = Some s0 ∧ user_of s0 = Some a ∧ s = Used a ∧
          is_Some (bids q' !! a) ∧ ∀ pr, announced q' = Some pr → pr ≤ bid (bids q') a.
Proof.
  unfold before_buying, l_start_resources, release, l2_drop_resources. intros Hs.
  destruct (alloc q !! r) as [s0|] eqn:Hq.
  2:{ destruct (announced q'); rewrite ?lookup_fmap, Hq in Hs; simplify_eq. }
  destruct (announced q') as [pr|] eqn:Hann; rewrite !lookup_fmap, Hq in Hs; simpl in Hs.
  - destruct s0 as [|c|c]; simpl in Hs; [simplify_eq; by left| |];
      (destruct (Nat.leb_spec0 pr (bid (bids q') c)); simpl in Hs; [|simplify_eq; by left]);
      (destruct (bids q' !! c) eqn:Hc; simpl in Hs; simplify_eq; [|by left]);
      right; eexists _, c; split_and!; try done; intros ? ?; by simplify_eq.
  - destruct s0 as [|c|c]; simpl in Hs; [simplify_eq; by left| |];
      (destruct (bids q' !! c) eqn:Hc; simpl in Hs; simplify_eq; [|by left]);
      right; eexists _, c; split_and!; done.
Qed.

Lemma before_buying_keeps q q' r s0 a :
  alloc q !! r = Some s0 → user_of s0 = Some a → is_Some (bids q' !! a) →
  (∀ pr, announced q' = Some pr → pr ≤ bid (bids q') a) →
  before_buying q q' !! r = Some (Used a).
Proof.
  intros Hr Hu [b Hb] Hann.
  unfold before_buying, l_start_resources, release, l2_drop_resources.
  destruct (announced q') as [pr|].
  - specialize (Hann pr eq_refl). rewrite !lookup_fmap, Hr. simpl. rewrite Hu.
    destruct (Nat.leb_spec0 pr (bid (bids q') a)); [|lia]. simpl. rewrite Hu, Hb.
    by destruct s0; simpl in *; simplify_eq.
  - rewrite !lookup_fmap, Hr. simpl. rewrite Hu, Hb.
    by destruct s0; simpl in *; simplify_eq.
Qed.

Lemma before_buying_some q q' r :
  is_Some (alloc q !! r) → is_Some (before_buying q q' !! r).
Proof.
  intros [s Hs]. unfold before_buying, l_start_resources, release, l2_drop_resources.
  destruct (announced q'); rewrite !lookup_fmap, Hs; by eexists.
Qed.

(* After a step a resource is in one of three conditions: just given to
   someone who accepts the asking price; unused; or in use by someone who had
   it before the step, is still in the market, and was not priced out. *)
Lemma step_lookup R q q' r s :
  p_market_step R q q' → alloc q' !! r = Some s →
  (∃ a, s = Starting a ∧ asking q' ≤ bid (bids q') a) ∨
  s = Unused ∨
  (∃ s0 a, alloc q !! r = Some s0 ∧ user_of s0 = Some a ∧ s = Used a ∧
           is_Some (bids q' !! a) ∧ ∀ pr, announced q' = Some pr → pr ≤ bid (bids q') a).
Proof.
  intros (_ & _ & alloc1 & Heq & _ & _ & Hprice & _) Hr.
  rewrite Heq, map_lookup_imap in Hr.
  destruct (before_buying q q' !! r) as [s1|] eqn:Hpre; simpl in Hr; [|done].
  destruct (alloc1 !! r) as [a|] eqn:Ha; simplify_eq.
  - left. exists a. split; [done|]. by eapply Hprice.
  - right. by apply before_buying_lookup in Hpre.
Qed.

Lemma step_keeps R q q' r s0 a :
  p_market_step R q q' →
  alloc q !! r = Some s0 → user_of s0 = Some a → is_Some (bids q' !! a) →
  (∀ pr, announced q' = Some pr → pr ≤ bid (bids q') a) →
  alloc q' !! r = Some (Used a).
Proof.
  intros (_ & _ & alloc1 & Heq & Hunused & _) Hr Hu Hin Hann.
  pose proof (before_buying_keeps q q' r s0 a Hr Hu Hin Hann) as Hpre.
  rewrite Heq, map_lookup_imap, Hpre. simpl. rewrite Hunused; [done|]. by rewrite Hpre.
Qed.

(* unsold only if everyone who accepts the asking price has a resource *)
Lemma step_sold R q q' r a :
  p_market_step R q q' → alloc q' !! r = Some Unused → asking q' ≤ bid (bids q') a →
  ∃ r' s', alloc q' !! r' = Some s' ∧ user_of s' = Some a.
Proof.
  intros (_ & _ & alloc1 & Heq & _ & _ & _ & Hfull) Hr Ha.
  rewrite Heq, map_lookup_imap in Hr.
  destruct (before_buying q q' !! r) as [s1|] eqn:Hpre; simpl in Hr; [|done].
  destruct (alloc1 !! r) eqn:Ha1; simplify_eq.
  by apply (Hfull r).
Qed.

(* a step does not remove resources *)
Lemma step_some R q q' r :
  p_market_step R q q' → is_Some (alloc q !! r) → is_Some (alloc q' !! r).
Proof.
  intros (_ & _ & alloc1 & Heq & _) Hr.
  destruct (before_buying_some q q' r Hr) as [s Hs].
  rewrite Heq, map_lookup_imap, Hs. simpl. destruct (alloc1 !! r); by eexists.
Qed.

(* a user whose bid is below the asking price, and who had nothing or was
   priced out by an announcement, has nothing after the step *)
Lemma no_buy R q q' v :
  p_market_step R q q' → bid (bids q') v < asking q' →
  (holds_nothing (alloc q) v ∨ ∃ pr, announced q' = Some pr ∧ bid (bids q') v < pr) →
  holds_nothing (alloc q') v.
Proof.
  intros Hstep Hlow Hbefore r s Hr Hu.
  destruct (step_lookup _ _ _ _ _ Hstep Hr)
    as [(a & -> & Hask)|[->|(s0 & a & Hq & Hu0 & -> & _ & Hin)]]; simpl in Hu; simplify_eq.
  - lia.
  - destruct Hbefore as [Hnothing|(pr & Hpr & Hlt)].
    + by apply (Hnothing r s0).
    + specialize (Hin pr Hpr). lia.
Qed.

(* a user with no resource does no useful work one step later *)
Lemma starts_first R q q' v r :
  p_market_step R q q' → holds_nothing (alloc q) v → alloc q' !! r ≠ Some (Used v).
Proof.
  intros Hstep Hnothing Hr.
  destruct (step_lookup _ _ _ _ _ Hstep Hr)
    as [(a & ? & _)|[?|(s0 & a & Hq & Hu0 & ? & _)]]; simplify_eq.
  by apply (Hnothing r s0).
Qed.

(* a participant who is not in the market has nothing (asking price positive) *)
Lemma left_holds_nothing R q q' a :
  p_market_step R q q' → bids q' !! a = None → 0 < asking q' →
  holds_nothing (alloc q') a.
Proof.
  intros Hstep Hout Hpos r s Hr Hu.
  destruct (step_lookup _ _ _ _ _ Hstep Hr)
    as [(a' & -> & Hask)|[->|(s0 & a' & _ & _ & -> & [? Hin] & _)]]; simpl in Hu; simplify_eq.
  unfold spot_market.bid in Hask. rewrite Hout in Hask. lia.
Qed.


Lemma toward_ge up down p c : p - down ≤ toward up down p c.
Proof. unfold toward. destruct (decide (p < c)); lia. Qed.


(** ** Runs under the pricing rule *)

Section run.

Variables (up down : nat) (target : gmap participant nat → nat) (tr : nat → state).
Hypothesis Hrun : ∀ i, p_market_step (trail_rule up down target) (tr i) (tr (S i)).

Notation p i := (price (tr i)).
Notation ann i := (announced (tr i)).

(* (technical) the price lemmas of preemption.v, for this run *)
Local Notation price_pending := (price_pending up down target tr Hrun).
Local Notation price_same := (price_same up down target tr Hrun).
Local Notation ann_some := (ann_some up down target tr Hrun).

Lemma asking_ge_price i : p i ≤ asking (tr i).
Proof. unfold asking. lia. Qed.


(** ** The attack *)

(* Any number of participants and resources.  Nothing is assumed about
   [target] after the rise, and nothing about who is given what. *)

Section attack.

(* a price t1 is announced at time 1; v bids b throughout; att is out of the
   market from time 2 *)
Variables (t1 b : nat) (v att : participant).
Hypothesis Hann1 : ann 1 = Some t1.
Hypothesis Hb : ∀ i, bid (bids (tr i)) v = b.
Hypothesis Hatt : ∀ i, 2 ≤ i → bids (tr i) !! att = None.
Hypothesis Hpos : ∀ i, 0 < p i.

(* The price falls by at most [down] every two steps.  Two cases, by whether
   an announcement can take effect in the next step. *)
Definition above (L i : nat) : Prop := L ≤ p i ∧ ∀ a, ann i = Some a → L ≤ a.
Definition nearly_above (L i : nat) : Prop := L ≤ p i ∧ ∀ a, ann i = Some a → L - down ≤ a.

Lemma above_next L i : above L i → nearly_above L (S i).
Proof.
  intros [Hp Ha]. split.
  - destruct (ann i) as [pr|] eqn:Hann.
    + destruct (price_pending i pr Hann) as [-> _]. by apply Ha.
    + by rewrite (price_same i Hann).
  - intros a (_ & -> & _)%ann_some.
    pose proof (toward_ge up down (p i) (target (bids (tr (S i))))). lia.
Qed.

Lemma nearly_above_next L i : nearly_above L i → above (L - down) (S i).
Proof.
  intros [Hp Ha]. split.
  - destruct (ann i) as [pr|] eqn:Hann.
    + destruct (price_pending i pr Hann) as [-> _]. by apply Ha.
    + rewrite (price_same i Hann). lia.
  - intros a (_ & -> & _)%ann_some.
    pose proof (toward_ge up down (p i) (target (bids (tr (S i))))). lia.
Qed.

Lemma falls_slowly j :
  above (t1 - j * down) (2 + 2 * j) ∧ nearly_above (t1 - j * down) (3 + 2 * j).
Proof.
  induction j as [|j [_ IH]].
  - assert (above (t1 - 0 * down) 2) as Hab.
    { destruct (price_pending 1 t1 Hann1) as [Hp Ha]. split; [simpl; lia|].
      intros a Ha'. simpl in *. congruence. }
    split; [done|]. by apply above_next.
  - apply nearly_above_next in IH.
    replace (t1 - j * down - down) with (t1 - S j * down) in IH by lia.
    replace (S (3 + 2 * j)) with (2 + 2 * S j) in IH by lia.
    split; [done|]. replace (3 + 2 * S j) with (S (2 + 2 * S j)) by lia.
    by apply above_next.
Qed.

Lemma asking_high j i : b < t1 - j * down → 1 ≤ i ≤ 3 + 2 * j → b < asking (tr i).
Proof.
  intros Hj Hi. destruct (decide (i = 1)) as [->|].
  { unfold asking. rewrite Hann1. simpl. lia. }
  assert (∃ j', j' ≤ j ∧ (i = 2 + 2 * j' ∨ i = 3 + 2 * j')) as (j' & Hj' & Hij).
  { exists ((i - 2) / 2). pose proof (Nat.div_mod_eq (i - 2) 2).
    pose proof (Nat.mod_upper_bound (i - 2) 2). lia. }
  assert (j' * down ≤ j * down) by (apply Nat.mul_le_mono_r; lia).
  pose proof (asking_ge_price i).
  destruct (falls_slowly j') as [[? _] [? _]]. destruct Hij as [->| ->]; lia.
Qed.

Lemma out_nothing j i :
  b < t1 - j * down → 1 ≤ i ≤ 3 + 2 * j → holds_nothing (alloc (tr i)) v.
Proof.
  intros Hj. induction i as [|i IH]; [lia|]. intros Hi.
  apply (no_buy _ _ _ _ (Hrun i)).
  - rewrite Hb. by apply (asking_high j).
  - destruct (decide (i = 0)) as [->|].
    + right. exists t1. rewrite Hb. split; [done|lia].
    + left. apply IH. lia.
Qed.

(* The victim's outage.  If j falls of [down] do not bring the announced
   price t1 down to v's bid, v does no useful work at times 1 to 4 + 2j. *)
Theorem victim_out j i :
  b < t1 - j * down → 1 ≤ i ≤ 4 + 2 * j → ¬ used_at tr i v.
Proof.
  intros Hj Hi [r Hr]. destruct (decide (i ≤ 3 + 2 * j)).
  - by apply (out_nothing j i Hj ltac:(lia) r (Used v)).
  - replace i with (S (3 + 2 * j)) in Hr by lia.
    apply (starts_first _ _ _ _ _ (Hrun (3 + 2 * j))) in Hr; [done|].
    apply (out_nothing j); [done|lia].
Qed.

Lemma att_nothing i : 2 ≤ i → holds_nothing (alloc (tr i)) att.
Proof.
  intros Hi. destruct i as [|i]; [lia|].
  apply (left_holds_nothing _ _ _ _ (Hrun i)); [by apply Hatt|].
  pose proof (asking_ge_price (S i)). pose proof (Hpos (S i)). lia.
Qed.

(* The attack.  A minimum charge period shorter than the outage does not
   cover it: at time 4 + 2j the victim is still out and the attacker is no
   longer billed. *)
Theorem attack_not_covered j m :
  b < t1 - j * down → m < 4 + 2 * j → ¬ pays_while_out m tr v att.
Proof.
  intros Hj Hm Hpays.
  destruct (Hpays (4 + 2 * j)) as [[r Hr]|(j0 & Hj0 & [r Hr])].
  - apply (victim_out j); [done|lia].
  - by apply (att_nothing (4 + 2 * j) ltac:(lia) r (Used att)).
  - destruct (decide (2 ≤ j0)); [|lia].
    by apply (att_nothing j0 ltac:(lia) r (Starting att)).
Qed.

(* with the naive rule, any rise that prices v out is enough *)
Corollary naive_billing_attacked : b < t1 → ¬ pays_while_out 0 tr v att.
Proof. intros. apply (attack_not_covered 0); simpl; lia. Qed.

(* a minimum charge period of 4 covers the notice and the restart.  It is not
   enough when one fall of [down] does not bring the price back to v's bid:
   for a rise of [up] above v's bid, that is when down < up. *)
Corollary four_not_enough : b + down < t1 → ¬ pays_while_out 4 tr v att.
Proof. intros. apply (attack_not_covered 1); lia. Qed.

End attack.


(** ** The repairs *)

Section repair.

(* The market is at rest at price P at time 0.  A rise to t1 is announced at
   time 1, and from time 2 the target is P again. *)
Variables (P t1 : nat).
Hypothesis Hp0 : p 0 = P.
Hypothesis Hann0 : ann 0 = None.
Hypothesis Hann1 : ann 1 = Some t1.
Hypothesis Hrise : P ≤ t1.
Hypothesis Htarget : ∀ i, 2 ≤ i → target (bids (tr i)) = P.

(* (technical) the price theorem of preemption.v, for this run *)
Local Notation price_ge :=
  (price_ge up down target tr Hrun P t1 Hp0 Hann0 Hann1 Hrise Htarget).
Local Notation price_recovers :=
  (price_recovers up down target tr Hrun P t1 Hp0 Hann0 Hann1 Hrise Htarget).


(** *** One resource *)

(* Who is served.  One resource, any number of participants.  At time 0 the
   resource is in use by v, who bids b, and nobody else bids as much as P.
   The attacker is in the market at time 1 only, with a bid of B that backs
   the rise to t1, which prices v out. *)

Section one_resource.

Variables (r0 : resource) (v att : participant) (b B : nat) (base : gmap participant nat).
Hypothesis Hone : ∀ r : resource, r = r0.
Hypothesis Hv0 : alloc (tr 0) !! r0 = Some (Used v).
Hypothesis Hbids : ∀ i, 2 ≤ i → bids (tr i) = base.
Hypothesis Hbids1 : bids (tr 1) = <[att := B]> base.
Hypothesis Hbase_att : base !! att = None.
Hypothesis Hbase_v : base !! v = Some b.
Hypothesis Honly : ∀ a, a ≠ v → bid base a < P.
Hypothesis HP : 0 < P.
Hypothesis HPb : P ≤ b.
Hypothesis Hbt : b < t1.
Hypothesis HtB : t1 ≤ B.

Lemma bid_v : bid base v = b.
Proof. unfold spot_market.bid. by rewrite Hbase_v. Qed.

Lemma att_ne_v : att ≠ v.
Proof. intros ->. congruence. Qed.

Lemma bid_1 a : a ≠ att → bid (bids (tr 1)) a = bid base a.
Proof. intros. unfold spot_market.bid. by rewrite Hbids1, lookup_insert_ne. Qed.

Lemma bid_1_att : bid (bids (tr 1)) att = B.
Proof. unfold spot_market.bid. by rewrite Hbids1, lookup_insert_eq. Qed.

(* whoever accepts a price of at least P, with the bids of [base], is v *)
Lemma accepts_is_v a pr : P ≤ pr → pr ≤ bid base a → a = v.
Proof.
  intros ? ?. destruct (decide (a = v)); [done|]. pose proof (Honly a ltac:(done)). lia.
Qed.

Lemma asking_1 : asking (tr 1) = t1.
Proof. unfold asking. rewrite (price_same 0 Hann0), Hp0, Hann1. simpl. lia. Qed.

Lemma has_r0 i : is_Some (alloc (tr i) !! r0).
Proof. induction i; [by eexists|]. by eapply step_some. Qed.

(* the attacker is given the resource at time 1 *)
Lemma attacker_given : alloc (tr 1) !! r0 = Some (Starting att).
Proof.
  destruct (has_r0 1) as [s Hs]. rewrite Hs.
  destruct (step_lookup _ _ _ _ _ (Hrun 0) Hs)
    as [(a & -> & Hask)|[->|(s0 & a & Hq & Hu0 & -> & _ & Hin)]].
  - rewrite asking_1 in Hask. destruct (decide (a = att)) as [->|]; [done|].
    rewrite bid_1 in Hask by done.
    assert (a = v) as -> by (apply (accepts_is_v a t1); lia). rewrite bid_v in Hask. lia.
  - destruct (step_sold _ _ _ _ att (Hrun 0) Hs) as (r' & s' & Hr' & Hu').
    { rewrite asking_1, bid_1_att. done. }
    rewrite (Hone r'), Hs in Hr'. by simplify_eq.
  - rewrite Hv0 in Hq. injection Hq as <-. simpl in Hu0. injection Hu0 as <-.
    specialize (Hin t1 Hann1). rewrite bid_1, bid_v in Hin by (symmetry; apply att_ne_v). lia.
Qed.

(* from time 2 nobody but v can have the resource *)
Lemma only_victim i s :
  alloc (tr (2 + i)) !! r0 = Some s → s = Unused ∨ user_of s = Some v.
Proof.
  revert s. induction i as [|i IH]; intros s Hs.
  - destruct (step_lookup _ _ _ _ _ (Hrun 1) Hs)
      as [(a & -> & Hask)|[->|(s0 & a & Hq & Hu0 & -> & [? Hin] & _)]]; [|by left|].
    + right. simpl. f_equal. rewrite Hbids in Hask by lia.
      apply (accepts_is_v a (asking (tr 2))); [|done].
      pose proof (asking_ge_price 2). destruct (price_ge 2 ltac:(lia)). lia.
    + rewrite attacker_given in Hq. injection Hq as <-. simpl in Hu0. injection Hu0 as <-.
      rewrite Hbids in Hin by lia. congruence.
  - replace (2 + S i) with (S (2 + i)) in Hs by lia.
    destruct (step_lookup _ _ _ _ _ (Hrun (2 + i)) Hs)
      as [(a & -> & Hask)|[->|(s0 & a & Hq & Hu0 & -> & _)]]; [|by left|].
    + right. simpl. f_equal. rewrite Hbids in Hask by lia.
      apply (accepts_is_v a (asking (tr (S (2 + i))))); [|done].
      pose proof (asking_ge_price (S (2 + i))).
      destruct (price_ge (S (2 + i)) ltac:(lia)). lia.
    + right. destruct (IH s0 Hq) as [->|Hv]; simpl in *; congruence.
Qed.

Section recovered.

Variable K : nat.
Hypothesis HK : up ≤ K * down.

(* once the market is back at rest, v has the resource *)
Lemma holds_again n :
  ∃ s, alloc (tr (2 + 2 * K + n)) !! r0 = Some s ∧ user_of s = Some v.
Proof.
  induction n as [|n (s & Hs & Hu)].
  - rewrite Nat.add_0_r. destruct (has_r0 (2 + 2 * K)) as [s Hs]. exists s. split; [done|].
    destruct (only_victim (2 * K) s Hs) as [->|]; [|done]. exfalso.
    destruct (price_recovers K (2 + 2 * K) HK ltac:(lia)) as [Hp Ha].
    destruct (step_sold _ _ _ _ v (Hrun (1 + 2 * K)) Hs) as (r' & s' & Hr' & Hu').
    { change (S (1 + 2 * K)) with (2 + 2 * K).
      rewrite Hbids, bid_v by lia. unfold asking. rewrite Hp, Ha. simpl. lia. }
    rewrite (Hone r') in Hr'. pose proof (eq_trans (eq_sym Hr') Hs). by simplify_eq.
  - exists (Used v). split; [|done].
    replace (2 + 2 * K + S n) with (S (2 + 2 * K + n)) by lia.
    apply (step_keeps _ _ _ _ _ _ (Hrun _) Hs Hu).
    + rewrite Hbids by lia. by eexists.
    + intros pr Hpr. destruct (price_recovers K (S (2 + 2 * K + n)) HK ltac:(lia)). congruence.
Qed.

Lemma used_again i : 3 + 2 * K ≤ i → used_at tr i v.
Proof.
  intros Hi. destruct (holds_again (i - (3 + 2 * K))) as (s & Hs & Hu).
  exists r0. replace i with (S (2 + 2 * K + (i - (3 + 2 * K)))) by lia.
  apply (step_keeps _ _ _ _ _ _ (Hrun _) Hs Hu).
  - rewrite Hbids by lia. by eexists.
  - intros pr Hpr.
    destruct (price_recovers K (S (2 + 2 * K + (i - (3 + 2 * K)))) HK ltac:(lia)). congruence.
Qed.

(* The billing repair.  A minimum charge period of 2 + 2K covers the outage. *)
Theorem repair_covers m : 2 + 2 * K ≤ m → pays_while_out m tr v att.
Proof.
  intros Hm i Hout. destruct (decide (i = 0)) as [->|].
  { destruct Hout. by exists r0. }
  destruct (decide (3 + 2 * K ≤ i)).
  { destruct Hout. by apply used_again. }
  right. exists 1. split; [lia|]. exists r0. apply attacker_given.
Qed.

End recovered.

(* The pricing repair.  If the price falls at least as fast as it rises, a
   minimum charge period of 4, the notice and the restart, is enough. *)
Corollary tuned_covers m : up ≤ down → 4 ≤ m → pays_while_out m tr v att.
Proof. intros. apply (repair_covers 1); lia. Qed.

End one_resource.

End repair.

End run.

End market.


(** ** The hypotheses can be met

   The slow run of preemption.v meets the hypotheses of [attack_not_covered]
   and of [repair_covers], which give its outage of 8 steps again.           *)

Local Notation victim := false (only parsing).
Local Notation attacker := true (only parsing).

Local Ltac each_time i :=
  do 10 (destruct i as [|i]; [solve [lia | vm_compute; done | vm_compute; lia]|]).

Theorem slow_run_attacked m : m < 8 → ¬ pays_while_out m slow_run victim attacker.
Proof.
  intros Hm.
  apply (attack_not_covered 5 2 top_bid slow_run slow_run_steps 15 10 victim attacker)
    with (j := 2); [done| | | |simpl; lia|lia].
  - intros i. each_time i. by vm_compute.
  - intros i Hi. each_time i. by vm_compute.
  - intros i. each_time i. vm_compute. lia.
Qed.

Theorem slow_run_repaired m : 8 ≤ m → pays_while_out m slow_run victim attacker.
Proof.
  intros Hm.
  apply (repair_covers 5 2 top_bid slow_run slow_run_steps 10 15) with
    (r0 := tt) (b := 10) (B := 100) (base := base_bids) (K := 3); try done; try lia.
  - intros i Hi. each_time i. by vm_compute.
  - by intros [].
  - intros i Hi. each_time i. done.
  - intros [] Hne; [vm_compute; lia|done].
Qed.


(** ** What is left out

   The repair for many resources.  [price_recovers] holds for any market;
   [repair_covers] is for one resource.  With several, the argument needs
   unit demand and a count of who is willing against how many resources.
   The other omissions are listed at the end of preemption.v.                *)
