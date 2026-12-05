(** * One step of the market, and the properties of the base market

    The base market of spot_market.v has four properties: a step is always
    possible, a step keeps the set of resources, a validity invariant, and
    allocation responds monotonically to the price.  This file proves what
    they become in the market of preemption.v, which adds the price lag,
    startup, changing bids, leaving, and a pricing rule.

    Neither repair loses them.  The minimum charge period is read off a run
    and does not change the step.  Tuning the pricing rule changes its rates,
    and Parts 1 and 2 hold for every pricing rule, Part 3 for every rate.

    Part 1: lemmas about one step (also used by preemption_general.v).
    Part 2: the set of resources, validity, monotonicity.
    Part 3: a step is always possible.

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


(** ** Part 1. One step, for any pricing rule *)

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

(* whoever is given a resource in a step had none just before buying *)
Lemma step_new R q q' r a :
  p_market_step R q q' → alloc q' !! r = Some (Starting a) →
  ∀ r' s', before_buying q q' !! r' = Some s' → user_of s' ≠ Some a.
Proof.
  intros (_ & _ & alloc1 & Heq & _ & Hnone & _) Hr.
  rewrite Heq, map_lookup_imap in Hr.
  destruct (before_buying q q' !! r) as [s1|] eqn:Hpre; simpl in Hr; [|done].
  destruct (alloc1 !! r) as [a'|] eqn:Ha; simplify_eq.
  - by eapply Hnone.
  - apply before_buying_lookup in Hpre as [?|(? & ? & _ & _ & ? & _)]; done.
Qed.

(* the price in force after a step was in force or announced before it *)
Lemma price_le_asking R q q' : p_market_step R q q' → price q' ≤ asking q.
Proof.
  intros (Hprice & _). unfold l2_price_step, asking in *.
  destruct (announced q) as [pr|]; simpl.
  - destruct Hprice as [_ ->]. lia.
  - rewrite Hprice. lia.
Qed.


(** ** Part 2. Resources, validity, monotonicity *)

Lemma before_buying_dom q q' : dom (before_buying q q') = dom (alloc q).
Proof.
  unfold before_buying, l_start_resources, release, l2_drop_resources.
  destruct (announced q'); by rewrite !dom_fmap_L.
Qed.

(* A step keeps the set of resources.  (market_step_dom in the base market) *)
Theorem step_dom R q q' : p_market_step R q q' → dom (alloc q') = dom (alloc q).
Proof.
  intros (_ & _ & alloc1 & Heq & _). rewrite Heq, <- (before_buying_dom q q').
  apply dom_imap_L. intros r. rewrite elem_of_dom. split.
  - intros [s Hs]. exists s. split; [done|]. by destruct (alloc1 !! r).
  - by intros (s & Hs & _).
Qed.

(* A valid state: every holder accepts the asking price, and a resource is
   unused only if everyone who accepts the asking price has one.
   (valid_state in the base market, with the asking price for the price) *)
Definition valid (q : state) : Prop :=
  (∀ r s a, alloc q !! r = Some s → user_of s = Some a → asking q ≤ bid (bids q) a) ∧
  (∀ r a, alloc q !! r = Some Unused → asking q ≤ bid (bids q) a →
     ∃ r' s', alloc q !! r' = Some s' ∧ user_of s' = Some a).

(* Validity is kept by a step in which nobody who stays lowers its bid.
   (valid_inv in the base market, where bids do not change.  The condition
   is needed: users are dropped on an announcement, not for lowering a bid) *)
Theorem valid_step R q q' :
  p_market_step R q q' → valid q →
  (∀ a, is_Some (bids q' !! a) → bid (bids q) a ≤ bid (bids q') a) →
  valid q'.
Proof.
  intros Hstep [Hacc _] Hbids. split.
  - intros r s a Hr Hu.
    destruct (step_lookup _ _ _ _ _ Hstep Hr)
      as [(a' & -> & Hask)|[->|(s0 & a' & Hq & Hu0 & -> & Hin & Hann)]];
      simpl in Hu; simplify_eq; [done|].
    pose proof (price_le_asking _ _ _ Hstep). specialize (Hacc _ _ _ Hq Hu0).
    specialize (Hbids _ Hin). unfold asking.
    destruct (announced q') as [pr|]; simpl; [specialize (Hann pr eq_refl)|]; lia.
  - intros r a Hr Ha. by eapply step_sold.
Qed.

(* If the asking price does not fall, no unused resource is taken.
   (monotonic_increasing in the base market) *)
Theorem rise_no_new R q q' r :
  p_market_step R q q' → valid q → bids q' = bids q →
  asking q ≤ asking q' → 0 < asking q' →
  alloc q !! r = Some Unused → alloc q' !! r = Some Unused.
Proof.
  intros Hstep [_ Hfull] Hbids Hle Hpos Hr.
  destruct (step_some _ _ _ r Hstep ltac:(by eexists)) as [s Hs]. rewrite Hs. f_equal.
  destruct (step_lookup _ _ _ _ _ Hstep Hs)
    as [(a & -> & Hask)|[->|(s0 & a & Hq & Hu0 & _)]]; [|done|].
  - (* a accepts the higher asking price, so it had a resource and kept it *)
    exfalso.
    destruct (Hfull r a Hr) as (r' & s' & Hr' & Hu'); [rewrite <- Hbids; lia|].
    apply (step_new _ _ _ _ _ Hstep Hs r' (Used a)); [|done].
    apply (before_buying_keeps q q' r' s' a Hr' Hu').
    + unfold spot_market.bid in Hask. destruct (bids q' !! a); [by eexists|lia].
    + intros pr Hpr. unfold asking in Hask. rewrite Hpr in Hask. simpl in Hask. lia.
  - rewrite Hr in Hq. by simplify_eq.
Qed.

(* If the asking price does not rise, every holder keeps its resource.
   (monotonic_decreasing in the base market) *)
Theorem fall_keeps R q q' r s a :
  p_market_step R q q' → valid q → bids q' = bids q →
  asking q' ≤ asking q → 0 < asking q →
  alloc q !! r = Some s → user_of s = Some a → alloc q' !! r = Some (Used a).
Proof.
  intros Hstep [Hacc _] Hbids Hle Hpos Hr Hu.
  specialize (Hacc r s a Hr Hu).
  apply (step_keeps _ _ _ _ _ _ Hstep Hr Hu); rewrite Hbids.
  - unfold spot_market.bid in Hacc. destruct (bids q !! a); [by eexists|lia].
  - intros pr Hpr.
    assert (pr ≤ asking q') by (unfold asking; rewrite Hpr; simpl; lia). lia.
Qed.


(** ** Part 3. A step is always possible *)

(* Buying in this market is buying in the base market, applied to who holds
   what.  So buy_exists of the base market carries over. *)
Lemma l2_buy_exists bm pr (al : gmap resource (resource_state participant)) :
  pr ≠ 0 → ∃ al', l2_buy_resources participant resource bm pr al al'.
Proof.
  intros Hpr.
  destruct (buy_exists participant resource bm pr (user_of <$> al) Hpr)
    as (al0 & alloc1 & -> & Hheld & Hnone & Hprice & Hfull).
  (* the base market may name resources outside al: leave those out *)
  set (new := map_imap (λ r (_ : resource_state participant), alloc1 !! r) al).
  assert (∀ r, new !! r = match al !! r with Some _ => alloc1 !! r | None => None end)
    as Hnew.
  { intros r. unfold new. rewrite map_lookup_imap. by destruct (al !! r). }
  eexists. exists new. split_and!; [done| | | |].
  - intros r Hr. rewrite Hnew. destruct (al !! r) as [s|] eqn:Hs; [|done].
    destruct s as [|a|a]; [done| |]; apply (Hheld r a); by rewrite lookup_fmap, Hs.
  - intros r a Ha r' s' Hs' Hu. rewrite Hnew in Ha. destruct (al !! r); [|done].
    apply (Hnone r a Ha r'). by rewrite lookup_fmap, Hs', <- Hu.
  - intros r a Ha. rewrite Hnew in Ha. destruct (al !! r); [|done]. by apply (Hprice r).
  - intros r Hr Hs a Hbid. rewrite Hnew, Hs in Hr.
    destruct (Hfull r Hr ltac:(by rewrite lookup_fmap, Hs) a Hbid) as (r' & Hr').
    rewrite map_lookup_imap, lookup_fmap in Hr'.
    destruct (al !! r') as [s'|] eqn:Hs'; simpl in Hr'; [|done].
    exists r'. rewrite map_lookup_imap, Hs'. simpl. rewrite Hnew, Hs'.
    destruct (alloc1 !! r') as [a'|]; simplify_eq; by eexists.
Qed.

(* the price in force and any pending price are positive *)
Definition positive (q : state) : Prop :=
  0 < price q ∧ ∀ pr, announced q = Some pr → 0 < pr.

Lemma toward_pos up down p c : 0 < p → 0 < c → 0 < toward up down p c.
Proof. intros. unfold toward. destruct (decide (p < c)); lia. Qed.

(* From a state with positive prices, and whatever the bids become, the
   market under the trailing rule can step, for any rates, if the target for
   the new bids is not 0.  The prices stay positive, so it can step again.
   (buy_exists in the base market, which also needs a price that is not 0) *)
Theorem step_exists up down target q bm :
  0 < target bm → positive q →
  ∃ q', p_market_step (trail_rule up down target) q q' ∧ bids q' = bm ∧ positive q'.
Proof.
  intros Htarget [Hp Ha].
  set (pr' := match announced q with Some pr => pr | None => price q end).
  set (ann' := match announced q with
               | Some _ => None
               | None => let t := toward up down (price q) (target bm) in
                         if decide (t = price q) then None else Some t
               end).
  assert (0 < pr') as Hpr'.
  { unfold pr'. destruct (announced q) eqn:?; [by apply Ha|done]. }
  assert (∀ a, ann' = Some a → 0 < a) as Hann'.
  { unfold ann'. intros a. destruct (announced q); [done|]. simpl.
    destruct (decide (_ = _)); [done|]. intros [= <-]. by apply toward_pos. }
  destruct (l2_buy_exists bm (Nat.max pr' (default 0 ann'))
              (l_start_resources participant resource
                 (release bm (l2_drop_resources participant resource bm ann' (alloc q)))))
    as [al' Hbuy]; [lia|].
  exists (Build_l2_state participant resource al' pr' ann' bm).
  split; [split_and!|split; [done|by split]].
  - unfold l2_price_step. simpl. unfold pr', ann'. by destruct (announced q).
  - intros Hnone. simpl. unfold ann'. by rewrite Hnone.
  - exact Hbuy.
Qed.

End market.


(** ** Part 4. The slow run is valid throughout

   The hypotheses of Part 2 can be met.  Every state of the slow run of
   preemption.v is valid, during the attack as well: the step into each time
   satisfies the condition of [valid_step].                                  *)

Lemma slow_run_valid i : valid (slow_run i).
Proof.
  induction i as [|i IH].
  - split.
    + intros [] s a Hr Hu. vm_compute in Hr. injection Hr as <-.
      vm_compute in Hu. injection Hu as <-. vm_compute. lia.
    + intros [] a Hr. vm_compute in Hr. discriminate Hr.
  - apply (valid_step _ _ _ (slow_run_steps i) IH). intros a [b Hb]. revert Hb.
    do 10 (destruct i as [|i];
           [destruct a; vm_compute; first [lia | discriminate | intros; lia]|]).
    destruct a; vm_compute; first [lia | discriminate | intros; lia].
Qed.
