(** * The preemption attack, with a pricing rule that trails demand

    The attack.  Bid high enough to make the price rise, so that a user is
    dropped; take the freed resource; leave while it is still starting up.
    A market that charges only for useful time charges the attacker nothing.
    The dropped user is out until the price has come back down.

    Two repairs.  A minimum charge period that lasts as long as the outage,
    or a pricing rule that falls at least as fast as it rises, which shortens
    the outage and so the charge period that is needed.

    This file has the market, the pricing rule with a theorem on how fast the
    price comes back, and two runs that show the attack and both repairs.
    preemption_steps.v proves that this market keeps the properties of the
    base market.  preemption_general.v proves the attack and the billing
    repair for all runs.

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

(* the allocation just before buying.  Leaving comes before starting, so a
   user who leaves during startup does no useful work. *)
Definition before_buying (q q' : state) : gmap resource (resource_state participant) :=
  l_start_resources participant resource
    (release (bids q')
       (l2_drop_resources participant resource (bids q') (announced q') (alloc q))).

Definition p_market_step (R : pricing_rule) (q q' : state) : Prop :=
  l2_price_step participant resource q q' ∧ R q q' ∧
  l2_buy_resources participant resource (bids q') (asking q') (before_buying q q') (alloc q').

(* Billing is read off a run, a function from time to states. *)

(* a is doing useful work at time i *)
Definition used_at (tr : nat → state) (i : nat) (a : participant) : Prop :=
  ∃ r, alloc (tr i) !! r = Some (Used a).

(* a was given a resource in the step into time i *)
Definition given_at (tr : nat → state) (i : nat) (a : participant) : Prop :=
  ∃ r, alloc (tr i) !! r = Some (Starting a).

(* a is billed at time i: it is doing useful work, or it was given a resource
   less than m steps ago.  m = 0 is the naive rule, useful time only. *)
Definition billed (m : nat) (tr : nat → state) (a : participant) (i : nat) : Prop :=
  used_at tr i a ∨ ∃ j, j ≤ i < j + m ∧ given_at tr j a.

(* The conjecture: whenever v is without service, att is being billed.
   (this is about one run: see Part 4) *)
Definition pays_while_out (m : nat) (tr : nat → state) (v att : participant) : Prop :=
  ∀ i, ¬ used_at tr i v → billed m tr att i.

(* If v is out exactly at times 1 to T, and att is given a resource at time 1
   only and never does useful work, the conjecture holds exactly when the
   minimum charge period is at least T. *)
Lemma covered_iff (tr : nat → state) (v att : participant) (T m : nat) :
  1 ≤ T →
  (∀ i, used_at tr i v ↔ i = 0 ∨ T < i) →
  (∀ j, given_at tr j att ↔ j = 1) →
  (∀ i, ¬ used_at tr i att) →
  pays_while_out m tr v att ↔ T ≤ m.
Proof.
  intros HT Hv Hgiven Hatt. split.
  - intros Hpays. destruct (Hpays T) as [Hu|(j & Hj & Hg)].
    + intros Hu%Hv. lia.
    + by apply Hatt in Hu.
    + apply Hgiven in Hg. lia.
  - intros Hm i Hout. right. exists 1.
    assert (¬ (i = 0 ∨ T < i)) by (intros Hi; by apply Hout, Hv).
    split; [lia|]. by apply Hgiven.
Qed.


(** ** Part 2. The pricing rule *)

(* from price p, move toward c: up by at most [up], down by at most [down] *)
Definition toward (up down p c : nat) : nat :=
  if decide (p < c) then Nat.min c (p + up) else Nat.max c (p - down).

(* The rule.  [target] reads off the bids the price the seller is heading for
   (for example the lowest winning bid); a platform does not document it.
   When no price is pending, the seller announces the move toward it, unless
   that is the current price.  [up] and [down] are the rates one would fit
   from price history. *)
Definition trail_rule (up down : nat) (target : gmap participant nat → nat) : pricing_rule :=
  λ q q', announced q = None →
    announced q' = (let t := toward up down (price q) (target (bids q')) in
                    if decide (t = price q) then None else Some t).

Lemma toward_le up down p c : toward up down p c ≤ p + up.
Proof. unfold toward. destruct (decide (p < c)); lia. Qed.

(* at or above the target, the price falls by [down], but not past the target *)
Lemma toward_fall up down p c : c ≤ p → toward up down p c = Nat.max c (p - down).
Proof. intros. unfold toward. destruct (decide (p < c)); lia. Qed.


(** *** The price after a spike *)

(* a run of the market under the rule *)
Section run.

Variables (up down : nat) (target : gmap participant nat → nat) (tr : nat → state).
Hypothesis Hrun : ∀ i, p_market_step (trail_rule up down target) (tr i) (tr (S i)).

Notation p i := (price (tr i)).
Notation ann i := (announced (tr i)).

(* a pending price takes effect in the next step, when nothing is announced *)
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

(* an announcement is made only when nothing is pending *)
Lemma ann_some i a :
  ann (S i) = Some a →
  ann i = None ∧ a = toward up down (p i) (target (bids (tr (S i)))) ∧ a ≠ p i.
Proof.
  intros Ha. destruct (ann i) as [pr|] eqn:Hann.
  { destruct (price_pending i pr Hann). congruence. }
  rewrite (ann_rule i Hann) in Ha. simpl in Ha.
  destruct (decide (_ = _)); by simplify_eq.
Qed.


Section spike.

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

End spike.

End run.

End market.


(** ** Part 3. Two runs

   One resource.  The victim bids 10 throughout; the attacker bids 100 at
   time 1 only.  The target is the highest bid, and up = 5.

   The slow run: down = 2.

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

   The victim is out at times 1 to 8, and the attacker is never Used.

   The tuned run: down = 5, so the price falls as fast as it rises.

     time   resource            price   announced
      0     Used victim          10        -
      1     Starting attacker    10       15
      2     Unused               15        -
      3     Unused               15       10
      4     Starting victim      10        -
      5...  Used victim          10        -

   The victim is out at times 1 to 4.

   In both runs the victim starts again at the time [price_recovers] gives
   for the price to be back, 2 + 2K: K = 3 in the slow run, K = 1 in the
   tuned one.                                                                *)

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

Definition tuned_run (i : nat) : l2_state bool unit :=
  match i with
  | 0 => st (Used victim) 10 None false
  | 1 => st (Starting attacker) 10 (Some 15) true
  | 2 => st Unused 15 None false
  | 3 => st Unused 15 (Some 10) false
  | 4 => st (Starting victim) 10 None false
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

Lemma tuned_run_steps i :
  p_market_step (trail_rule 5 5 top_bid) (tuned_run i) (tuned_run (S i)).
Proof.
  destruct i as [|[|[|[|[|i]]]]].
  - check_step ({[ tt := attacker ]} : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step ({[ tt := victim ]} : gmap unit bool).
  - check_step (∅ : gmap unit bool).
  - check_step (∅ : gmap unit bool).
Qed.

(* (technical) a fact about every time of a run is checked at times 0 to 9;
   later times are as time 9 *)
Local Ltac run_fact :=
  first [ intros [[] Hr]; vm_compute in Hr; discriminate Hr
        | split; [ intros [[] Hr]; vm_compute in Hr; first [lia | discriminate Hr]
                 | intros ?; first [lia | exists tt; by vm_compute] ] ].
Local Ltac each_time i :=
  do 10 (destruct i as [|i]; [solve [run_fact]|]); solve [run_fact].

(* The attack and the billing repair.  On the slow run the conjecture holds
   exactly when the minimum charge period covers the outage of 8 steps. *)
Theorem slow_run_covered_iff m : pays_while_out m slow_run victim attacker ↔ 8 ≤ m.
Proof. apply covered_iff; [lia|intros i; each_time i..]. Qed.

(* in particular it fails for the naive rule *)
Corollary slow_run_naive : ¬ pays_while_out 0 slow_run victim attacker.
Proof. intros Hpays%slow_run_covered_iff. lia. Qed.

(* The pricing repair.  On the tuned run a minimum charge period of 4 is
   enough: the rise and the fall each take one step to announce and one to
   take effect. *)
Theorem tuned_run_covered_iff m : pays_while_out m tuned_run victim attacker ↔ 4 ≤ m.
Proof. apply covered_iff; [lia|intros i; each_time i..]. Qed.


(** ** Part 4. What is left out

   1. All runs.  The two runs fix the bids and the rates.  For all runs,
      preemption_general.v proves the attack in any market and the billing
      repair in a market with one resource.  The repair for many resources is
      open: it needs unit demand and a count of who is willing against how
      many resources.

   2. The run without the attacker.  [pays_while_out] reads "v is not served"
      as harm.  That is right here, where v would otherwise be served at
      every time.  In general harm is a comparison with a second run.

   3. Money.  The conjecture counts billed steps, not amounts.

   4. An attacker that stays.  The price keeps rising, and the outage after
      it leaves is longer than any fixed minimum charge period.

   5. No rise.  If the rule does not react to the attacker's bid, nothing
      happens and there is nothing to cover.                                 *)
