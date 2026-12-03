(** * The preemption attack, with a pricing rule that trails demand

    The attack.  Bid high enough to make the price rise, so that a user is
    dropped; take the freed resource; leave while it is still starting up.
    A market that charges only for useful time charges the attacker nothing.
    The dropped user is out until the price has come back down.

    Two repairs.  A minimum charge period that lasts as long as the outage,
    or a pricing rule that falls at least as fast as it rises, which shortens
    the outage and so the charge period that is needed.

    Part 1: the market.  event_lag2 of spot_market.v with three additions.
    Part 2: the pricing rule.
    Part 3: the attack, for any number of participants and resources.
    Part 4: the repairs.  The price, for any market; who is served, for a
            market with one resource.
    Part 5: one concrete run that meets the hypotheses of Parts 3 and 4.
    Part 6: what is left out.

    Nothing in this file is admitted.                                        *)

From stdpp Require Import gmap.
From MarketModels Require Import spot_market.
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


(** ** Part 1. The market *)

(* Addition 1: leaving.  In event_lag2 users are dropped only when a price is
   announced.  Here a user who is no longer in the bid map gives its resource
   back. *)
Definition release (bm : gmap participant nat)
    (al : gmap resource (resource_state participant)) :=
  (λ s, match user_of s with
        | Some a => match bm !! a with Some _ => s | None => Unused end
        | None => s
        end) <$> al.

(* Addition 2: a slot for the pricing rule.  A rule says which announcements
   are allowed in a step.  event_lag2 allows any. *)
Definition pricing_rule := state → state → Prop.

(* Addition 3: buyers must accept an announced price as well as the current
   one.  In event_lag2 a user dropped by an announcement can buy the resource
   back in the same step, at the old price. *)
Definition asking (q : state) : nat := Nat.max (price q) (default 0 (announced q)).

(* the allocation just before buying: users priced out by an announcement
   have dropped, leavers have given their resources back, and Starting
   resources have moved to Used.  Leaving comes before starting, so a user
   who leaves during startup does no useful work. *)
Definition before_buying (q q' : state) : gmap resource (resource_state participant) :=
  l_start_resources participant resource
    (release (bids q')
       (l2_drop_resources participant resource (bids q') (announced q') (alloc q))).

Definition p_market_step (R : pricing_rule) (q q' : state) : Prop :=
  l2_price_step participant resource q q' ∧ R q q' ∧
  l2_buy_resources participant resource (bids q') (asking q') (before_buying q q') (alloc q').

(* Billing is read off a run, a function from time to states. *)

(* a has no resource *)
Definition holds_nothing (al : gmap resource (resource_state participant))
    (a : participant) : Prop :=
  ∀ r s, al !! r = Some s → user_of s ≠ Some a.

(* a is doing useful work at time i *)
Definition used_at (tr : nat → state) (i : nat) (a : participant) : Prop :=
  ∃ r, alloc (tr i) !! r = Some (Used a).

(* a was given a resource in the step into time i *)
Definition given_at (tr : nat → state) (i : nat) (a : participant) : Prop :=
  ∃ r, alloc (tr i) !! r = Some (Starting a).

(* a is billed at time i when the minimum charge period is m: it is doing
   useful work, or it was given a resource less than m steps ago.
   m = 0 is the naive rule, useful time only. *)
Definition billed (m : nat) (tr : nat → state) (a : participant) (i : nat) : Prop :=
  used_at tr i a ∨ ∃ j, j ≤ i < j + m ∧ given_at tr j a.

(* The conjecture, for a user v and a participant att: whenever v is without
   service, att is being billed.
   (this is about one run.  it is meant for a v that would be served at every
   time if att were absent: see Part 6) *)
Definition pays_while_out (m : nat) (tr : nat → state) (v att : participant) : Prop :=
  ∀ i, ¬ used_at tr i v → billed m tr att i.


(** *** One step, for any pricing rule *)

(* just before buying, a resource is unused, or in use by someone who had it
   before the step, is still in the market, and was not priced out *)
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

(* a user who has a resource, stays in the market, and is not priced out is
   doing useful work on it after the step *)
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

(* if a resource is unsold after a step, everyone who accepts the asking
   price has a resource *)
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

(* a user with no resource is not doing useful work one step later: a new
   resource has to start up first *)
Lemma starts_first R q q' v r :
  p_market_step R q q' → holds_nothing (alloc q) v → alloc q' !! r ≠ Some (Used v).
Proof.
  intros Hstep Hnothing Hr.
  destruct (step_lookup _ _ _ _ _ Hstep Hr)
    as [(a & ? & _)|[?|(s0 & a & Hq & Hu0 & ? & _)]]; simplify_eq.
  by apply (Hnothing r s0).
Qed.

(* a participant who is not in the market has nothing, when the asking price
   is positive *)
Lemma left_holds_nothing R q q' a :
  p_market_step R q q' → bids q' !! a = None → 0 < asking q' →
  holds_nothing (alloc q') a.
Proof.
  intros Hstep Hout Hpos r s Hr Hu.
  destruct (step_lookup _ _ _ _ _ Hstep Hr)
    as [(a' & -> & Hask)|[->|(s0 & a' & _ & _ & -> & [? Hin] & _)]]; simpl in Hu; simplify_eq.
  unfold spot_market.bid in Hask. rewrite Hout in Hask. lia.
Qed.


(** ** Part 2. The pricing rule *)

(* from price p, move toward c: up by at most [up], down by at most [down] *)
Definition toward (up down p c : nat) : nat :=
  if decide (p < c) then Nat.min c (p + up) else Nat.max c (p - down).

(* The rule.  [target] reads a price off the current bids: the price the
   seller is heading for (for example the lowest bid that still wins a
   resource).  When no price is pending, the seller moves toward it and
   announces the result, unless that is the current price.  [up] and [down]
   are the rates one would fit from price history; [target] is the part of
   the rule a platform does not document. *)
Definition trail_rule (up down : nat) (target : gmap participant nat → nat) : pricing_rule :=
  λ q q', announced q = None →
    announced q' = (let t := toward up down (price q) (target (bids q')) in
                    if decide (t = price q) then None else Some t).

Lemma toward_ge up down p c : p - down ≤ toward up down p c.
Proof. unfold toward. destruct (decide (p < c)); lia. Qed.

Lemma toward_le up down p c : toward up down p c ≤ p + up.
Proof. unfold toward. destruct (decide (p < c)); lia. Qed.

(* at or above the target, the price falls by [down], but not past the target *)
Lemma toward_fall up down p c : c ≤ p → toward up down p c = Nat.max c (p - down).
Proof. intros. unfold toward. destruct (decide (p < c)); lia. Qed.


(** ** Runs under the pricing rule *)

Section run.

Variables (up down : nat) (target : gmap participant nat → nat) (tr : nat → state).
Hypothesis Hrun : ∀ i, p_market_step (trail_rule up down target) (tr i) (tr (S i)).

Notation p i := (price (tr i)).
Notation ann i := (announced (tr i)).

(* a pending price takes effect in the next step, and nothing is announced
   in that step *)
Lemma price_pending i pr : ann i = Some pr → p (S i) = pr ∧ ann (S i) = None.
Proof.
  intros Hann. destruct (Hrun i) as (Hprice & _).
  unfold l2_price_step in Hprice. rewrite Hann in Hprice. by destruct Hprice.
Qed.

Lemma price_same i : ann i = None → p (S i) = p i.
Proof.
  intros Hann. destruct (Hrun i) as (Hprice & _).
  unfold l2_price_step in Hprice. by rewrite Hann in Hprice.
Qed.

Lemma ann_rule i :
  ann i = None →
  ann (S i) = (let t := toward up down (p i) (target (bids (tr (S i)))) in
               if decide (t = p i) then None else Some t).
Proof. intros Hann. destruct (Hrun i) as (_ & Hrule & _). by apply Hrule. Qed.

(* an announcement is made only when nothing is pending, and is the move
   toward the target *)
Lemma ann_some i a :
  ann (S i) = Some a →
  ann i = None ∧ a = toward up down (p i) (target (bids (tr (S i)))) ∧ a ≠ p i.
Proof.
  intros Ha. destruct (ann i) as [pr|] eqn:Hann.
  { destruct (price_pending i pr Hann). congruence. }
  rewrite (ann_rule i Hann) in Ha. simpl in Ha.
  destruct (decide (_ = _)); by simplify_eq.
Qed.

Lemma asking_ge_price i : p i ≤ asking (tr i).
Proof. unfold asking. lia. Qed.


(** ** Part 3. The attack *)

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

(* so the asking price stays above b for as long as j falls of [down] do not
   bring t1 down to b *)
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


(** ** Part 4. The repairs *)

Section repair.

(* The market is at rest at price P at time 0.  A rise to t1 is announced at
   time 1, and from time 2 the target is P again. *)
Variables (P t1 : nat).
Hypothesis Hp0 : p 0 = P.
Hypothesis Hann0 : ann 0 = None.
Hypothesis Hann1 : ann 1 = Some t1.
Hypothesis Hrise : P ≤ t1.
Hypothesis Htarget : ∀ i, 2 ≤ i → target (bids (tr i)) = P.

Lemma rise_le : t1 ≤ P + up.
Proof.
  pose proof (ann_rule 0 Hann0) as Ha. rewrite Hann1 in Ha. simpl in Ha.
  destruct (decide (_ = _)); [done|]. injection Ha as Ha.
  rewrite Ha, Hp0. apply toward_le.
Qed.

(* the price does not go below P *)
Lemma price_ge i : 1 ≤ i → P ≤ p i ∧ ∀ a, ann i = Some a → P ≤ a.
Proof.
  induction i as [|i IH]; [lia|]. intros _. destruct (decide (i = 0)) as [->|].
  { rewrite (price_same 0 Hann0), Hp0, Hann1. split; [done|]. intros; by simplify_eq. }
  destruct IH as [Hp Ha]; [lia|]. split.
  - destruct (ann i) as [pr|] eqn:Hann.
    + destruct (price_pending i pr Hann) as [-> _]. by apply Ha.
    + by rewrite (price_same i Hann).
  - intros a (_ & -> & _)%ann_some. rewrite Htarget by lia.
    rewrite toward_fall by done. lia.
Qed.

(* once back at P with nothing pending, the market stays there *)
Lemma rest_stays i n : 1 ≤ i → p i = P → ann i = None → p (i + n) = P ∧ ann (i + n) = None.
Proof.
  intros Hi Hp Ha. induction n as [|n [IHp IHa]].
  { by rewrite Nat.add_0_r. }
  replace (i + S n) with (S (i + n)) by lia. split.
  - by rewrite (price_same _ IHa).
  - rewrite (ann_rule _ IHa), IHp, Htarget by lia. simpl.
    rewrite toward_fall by done. destruct (decide (_ = _)); [done|lia].
Qed.

(* after k falls the price is at most t1 - k * down, or P if that is higher *)
Lemma price_path k :
  p (2 + 2 * k) ≤ Nat.max P (t1 - k * down) ∧ ann (2 + 2 * k) = None.
Proof.
  induction k as [|k [IHp IHa]].
  { destruct (price_pending 1 t1 Hann1) as [Hp Ha]. simpl in *. split; [lia|done]. }
  replace (2 + 2 * S k) with (S (S (2 + 2 * k))) by lia.
  set (i := 2 + 2 * k) in *.
  destruct (price_ge i ltac:(lia)) as [Hge _].
  pose proof (ann_rule i IHa) as Hrule. rewrite Htarget in Hrule by lia. simpl in Hrule.
  rewrite toward_fall in Hrule by done.
  destruct (decide (Nat.max P (p i - down) = p i)) as [Heq|Hne].
  - (* nothing is announced: the price is P, or [down] is 0 *)
    pose proof (price_same i IHa) as Hp1.
    pose proof (price_same (S i) Hrule) as Hp2.
    pose proof (ann_rule (S i) Hrule) as Hrule2. rewrite Htarget in Hrule2 by lia.
    simpl in Hrule2. rewrite toward_fall in Hrule2 by lia. rewrite Hp1 in Hrule2.
    destruct (decide (Nat.max P (p i - down) = p i)); [|done].
    split; [|done]. rewrite Hp2, Hp1.
    destruct (decide (p i = P)); [lia|].
    assert (down = 0) as -> by lia. rewrite Nat.mul_0_r in *. lia.
  - destruct (price_pending (S i) _ Hrule) as [Hp2 Ha2]. split; [|done].
    rewrite Hp2. lia.
Qed.

(* The pricing repair, as a fact about the price.  If K falls of [down] undo
   a rise of [up], the market is back at rest from time 2 + 2K.  With
   up ≤ down that is time 4. *)
Theorem price_recovers K i :
  up ≤ K * down → 2 + 2 * K ≤ i → p i = P ∧ ann i = None.
Proof.
  intros HK Hi. destruct (price_path K) as [Hp Ha].
  destruct (price_ge (2 + 2 * K) ltac:(lia)) as [Hge _]. pose proof rise_le.
  replace i with (2 + 2 * K + (i - (2 + 2 * K))) by lia.
  apply rest_stays; [lia|lia|done].
Qed.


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


(** ** Part 5. One concrete run

   The hypotheses of Parts 3 and 4 can be met.  One resource; the victim bids
   10 throughout; the attacker bids 100 at time 1 only; the target is the
   highest bid; up = 5 and down = 2.

     time   resource            price   announced
      0     Used victim          10        -
      1     Starting attacker    10       15       (the victim is dropped)
      2     Unused               15        -       (the attacker has left)
      3     Unused               15       13
      4     Unused               13        -
      5     Unused               13       11
      6     Unused               11        -
      7     Unused               11       10
      8     Starting victim      10        -
      9...  Used victim          10        -

   The victim is out at times 1 to 8, and the attacker is never Used.        *)

Local Notation victim := false (only parsing).
Local Notation attacker := true (only parsing).

Definition top_bid (bm : gmap bool nat) : nat := map_fold (λ _ b acc, Nat.max b acc) 0 bm.

Definition base_bids : gmap bool nat := {[ victim := 10 ]}.

Definition st (res : resource_state bool) (p : nat) (ann : option nat) (att_in : bool)
    : l2_state bool unit :=
  Build_l2_state bool unit {[ tt := res ]} p ann
    (if att_in then <[ attacker := 100 ]> base_bids else base_bids).

Definition slow_run (i : nat) : l2_state bool unit :=
  match i with
  | 0 => st (Used victim) 10 None false
  | 1 => st (Starting attacker) 10 (Some 15) true
  | 2 => st Unused 15 None false
  | 3 => st Unused 15 (Some 13) false
  | 4 => st Unused 13 None false
  | 5 => st Unused 13 (Some 11) false
  | 6 => st Unused 11 None false
  | 7 => st Unused 11 (Some 10) false
  | 8 => st (Starting victim) 10 None false
  | _ => st (Used victim) 10 None false
  end.

(* (technical) tactics that check one step of the run; [bought] says who buys
   the resource in the step *)
Local Ltac buy_ok bought :=
  exists bought; split_and!;
  [ by vm_compute
  | intros [] Hne; first [reflexivity | exfalso; apply Hne; reflexivity]
  | intros [] a Ha [] s' Hs' Hu; vm_compute in Ha, Hs'; simplify_eq; try by vm_compute in Hu
  | intros [] a Ha; vm_compute in Ha; simplify_eq; vm_compute; lia
  | intros [] Ha Hpre; vm_compute in Ha, Hpre; simplify_eq;
    intros [] Hb; vm_compute in Hb; lia ].
Local Ltac check_step bought :=
  split_and!; [by vm_compute | intros Hn; by vm_compute in Hn |- * | buy_ok bought].

Lemma slow_run_steps i :
  p_market_step (trail_rule 5 2 top_bid) (slow_run i) (slow_run (S i)).
Proof.
  destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]].
  - check_step ({[ tt := attacker ]} : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step ({[ tt := victim ]} : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step (∅ : gmap unit bool).
Qed.

(* (technical) facts about every time of the run are checked at times 0 to 9;
   later times are as time 9 *)
Local Ltac each_time i :=
  do 10 (destruct i as [|i]; [solve [lia | vm_compute; done | vm_compute; lia]|]).

(* The attack: a minimum charge period shorter than 8 does not cover the
   outage. *)
Theorem slow_run_attacked m : m < 8 → ¬ pays_while_out m slow_run victim attacker.
Proof.
  intros Hm.
  apply (attack_not_covered 5 2 top_bid slow_run slow_run_steps 15 10 victim attacker)
    with (j := 2); [done| | | |simpl; lia|lia].
  - intros i. each_time i. by vm_compute.
  - intros i Hi. each_time i. by vm_compute.
  - intros i. each_time i. vm_compute. lia.
Qed.

(* The billing repair: a minimum charge period of 8 or more covers it. *)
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

Corollary slow_run_covered_iff m : pays_while_out m slow_run victim attacker ↔ 8 ≤ m.
Proof.
  split; [|apply slow_run_repaired].
  intros Hpays. destruct (decide (8 ≤ m)); [done|].
  destruct (slow_run_attacked m); [lia|done].
Qed.


(** ** Part 6. What is left out

   1. Many resources, for the repairs.  [price_recovers] holds for any market.
      That the victim is then served again ([repair_covers]) is proved for one
      resource.  With several, someone else may take the freed resource, and
      the argument needs unit demand (l2_buy_resources lets a participant with
      no resource buy two at once) and a count of who is willing against how
      many resources there are.

   2. The run without the attacker.  [pays_while_out] looks at one run, and
      reads "v is not served" as harm.  In Part 4 this is justified by the
      setting: at rest, with nobody else bidding P, v would be served at every
      time.  In general harm is a comparison with a second run in which
      everyone else bids the same and the attacker is absent.

   3. Money.  The conjecture counts billed steps.  It does not compare what
      the attacker pays with what the victim loses.

   4. An attacker that stays.  Here the attacker is in the market for one
      step.  If it stays, the price keeps rising, and the outage after it
      leaves is longer than any fixed minimum charge period.

   5. No rise.  Part 4 assumes that a price above v's bid is announced at
      time 1.  If the rule does not react to the attacker's bid, nothing
      happens and there is nothing to cover.

   6. [target] is a parameter.  The lowest winning bid is one choice; Part 5
      uses the highest bid, which is the same thing with one resource.

   7. The three additions of Part 1 are changes to event_lag2.  Without
      leaving, the attacker does one step of useful work before it can go.
      Without the asking price, a dropped user can buy back at the old price
      in the same step, and then holds a resource it has been priced out of.  *)
