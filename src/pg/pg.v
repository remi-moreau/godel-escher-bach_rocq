From Stdlib Require Import Utf8 List Lia.


Inductive pg_symbol := pg_p | pg_g | pg_d.
(* We use d as the dash - *)


Definition pg_string := list pg_symbol.

Abbreviation p := (cons pg_p nil).
Abbreviation g := (cons pg_g nil).
Abbreviation d := (cons pg_d nil).

Inductive pg_system : pg_string → Prop := 
| pg_axiom (x : pg_string) : ~(In pg_p x) → ~(In pg_g x) → pg_system (x ++ p ++ d ++ g ++ x ++ d)
| pg_cons (x y z : pg_string) : 
    ~(In pg_p x) → ~(In pg_g x) →
    ~(In pg_p y) → ~(In pg_g y) →
    ~(In pg_p z) → ~(In pg_g z) →
    pg_system (x ++ p ++ y ++ g ++ z) →
    pg_system (x ++ p ++ y ++ d ++ g ++ z ++ d).

Notation "⊢ x" := (pg_system x) (at level 51).

Lemma no_in_app (a : pg_symbol) (l r : pg_string) :
  ~In a l -> ~In a r -> ~In a (l ++ r).
Proof.
  intros Hl Hr Hin.
  apply (in_app_or l r a) in Hin.
  destruct Hin as [Hin | Hin].
  - contradiction.
  - contradiction.
Qed.

Lemma no_p_d : ~In pg_p d.
Proof.
  intro h. simpl in h. destruct h as [h | h].
  - discriminate h.
  - contradiction.
Qed.

Lemma no_g_d : ~In pg_g d.
Proof.
  intro h. simpl in h. destruct h as [h | h].
  - discriminate h.
  - contradiction.
Qed.

(* 1. Examples *)

Lemma ex1 : ⊢ (d ++ p ++ d ++ d ++ g ++ d) → ⊢ (d ++ p ++ d ++ d ++ d ++ g ++ d ++ d).
Proof.
    intros.
    change (pg_system (d ++ p ++ (d ++ d) ++ d ++ g ++ d ++ d)).
    apply pg_cons. all : auto. all : try intro h; try inversion h; try discriminate; try inversion H1; try discriminate; try simpl in *; try discriminate; try exact H0; try destruct h; try destruct H0; try discriminate; try assumption.
Qed.


(* 2. An obvious but tedious lemma *)

Lemma pg_form (l : pg_string) : ⊢ l → ∃ (x y z : pg_string),
    ~(In pg_p x) ∧ ~(In pg_g x) ∧
    ~(In pg_p y) ∧ ~(In pg_g y) ∧
    ~(In pg_p z) ∧ ~(In pg_g z) ∧
    l = x ++ p ++ y ++ g ++ z.
Proof.
(* AI GENERATED *)
    intros. induction H.
    - exists x ; exists d; exists (x ++ d). repeat split. all : try assumption. all : try intro h ; try inversion h; try discriminate; try inversion H1; try discriminate; try simpl in *; try discriminate. 
        + apply (in_app_or x d pg_p) in h. destruct h.
            * apply H. exact H1.
            * inversion H1. all: try discriminate. inversion H2.
        + apply (in_app_or x d pg_g) in h. destruct h.
            * apply H0. exact H1.
            * inversion H1. all: try discriminate. inversion H2.
    - 

      exists x. exists (y ++ d). exists (z ++ d). repeat split.
      + assumption.
      + assumption.
      + apply (no_in_app pg_p y d); auto using no_p_d.
      + apply (no_in_app pg_g y d); auto using no_g_d.
      + apply (no_in_app pg_p z d); auto using no_p_d.
      + apply (no_in_app pg_g z d); auto using no_g_d.
      + change (x ++ p ++ y ++ d ++ g ++ z ++ d =
                x ++ p ++ (y ++ d) ++ g ++ (z ++ d)).
        repeat rewrite app_assoc.
        reflexivity.
Qed.
     

(* 3. The addition isomorphism *)

Definition ntimes {A} (n : nat) (d : list A) := concat (repeat d n).

Lemma addition_to_pg (n m : nat) :
    n > 0 → m > 0 →
    ⊢ ((ntimes n d) ++ p ++ (ntimes m d) ++ g ++ (ntimes (n + m) d)).
Proof.
(*AI GENERATED PROOF*)
  assert (Hsnoc : forall k, ntimes (S k) d = ntimes k d ++ d).
  { induction k as [|k IH].
    - reflexivity.
    - change (d ++ ntimes (S k) d = (d ++ ntimes k d) ++ d).
      rewrite IH, <- app_assoc. reflexivity. }
  assert (Hno : forall k, ~In pg_p (ntimes k d) /\ ~In pg_g (ntimes k d)).
  { induction k as [|k [Hp Hg]].
    - simpl. auto.
    - rewrite Hsnoc. split; apply no_in_app; auto using no_p_d, no_g_d. }
  intros _ Hm.
  destruct m as [|m]; [lia|].
  induction m as [|m IH].
  - replace (n + 1) with (S n) by lia.
    rewrite (Hsnoc n).
    change (pg_system (ntimes n d ++ p ++ d ++ g ++ ntimes n d ++ d)).
    apply pg_axiom; apply Hno.
  - replace (n + S (S m)) with (S (n + S m)) by lia.
    rewrite (Hsnoc (S m)), (Hsnoc (n + S m)).
    repeat rewrite <- app_assoc.
    apply (pg_cons (ntimes n d) (ntimes (S m) d) (ntimes (n + S m) d));
      try apply Hno.
    apply IH. lia.
Qed.



Lemma decidable_eq (s t : pg_symbol) : {s = t} + {s <> t}.
Proof.
(*AI GENERATED PROOF*)
  decide equality.
Qed.

Lemma pg_to_addition (x y z : pg_string) :
    ~(In pg_p x) → ~(In pg_g x) →
    ~(In pg_p y) → ~(In pg_g y) →
    ~(In pg_p z) → ~(In pg_g z) →
    ⊢ (x ++ p ++ y ++ g ++ z) →
    (count_occ decidable_eq z pg_d) = (count_occ decidable_eq x pg_d) + (count_occ decidable_eq y pg_d).
Proof.
(*AI GENERATED PROOF*)
  assert (Hsplit : forall a (u v u' v' : pg_string),
      ~In a u -> ~In a u' ->
      u ++ a :: v = u' ++ a :: v' -> u = u' /\ v = v').
  { intros a u. induction u as [|h u IH]; intros v u' v' Hno Hno' Heq;
      destruct u' as [|h' u']; simpl in Heq.
    - inversion Heq. auto.
    - inversion Heq; subst. exfalso. apply Hno'. simpl. auto.
    - inversion Heq; subst. exfalso. apply Hno. simpl. auto.
    - injection Heq as Hhead Htail. subst h'.
      assert (Htailno : ~ In a u) by (intro Hin; apply Hno; simpl; auto).
      assert (Htailno' : ~ In a u') by (intro Hin; apply Hno'; simpl; auto).
      destruct (IH v u' v' Htailno Htailno' Htail) as [-> ->]. auto. }
  assert (Hbalance : forall l, pg_system l -> forall pre post,
      ~In pg_g pre -> l = pre ++ pg_g :: post ->
      count_occ decidable_eq pre pg_d = count_occ decidable_eq post pg_d).
  { intros l Hder. induction Hder as
        [a Hpa Hga | a b c Hpa Hga Hpb Hgb Hpc Hgc Hder IH];
      intros pre post Hpre Heq.
    - assert (Hleft : ~In pg_g (a ++ p ++ d)).
      { apply no_in_app; [exact Hga|].
        simpl. intros [H|[H|H]]; try discriminate; contradiction. }
      assert (E : (a ++ p ++ d) ++ pg_g :: (a ++ d) =
                    pre ++ pg_g :: post).
      { repeat rewrite <- app_assoc. exact Heq. }
      destruct (Hsplit pg_g (a ++ p ++ d) (a ++ d) pre post Hleft Hpre E)
        as [<- <-].
      repeat rewrite count_occ_app. simpl.
      destruct (decidable_eq pg_p pg_d) as [Hbad|_]; [discriminate|lia].
    - assert (Hleft : ~In pg_g (a ++ p ++ b ++ d)).
      { repeat apply no_in_app; try assumption.
        - simpl. intros [H|H]; [discriminate|contradiction].
        - exact no_g_d. }
      assert (E : (a ++ p ++ b ++ d) ++ pg_g :: (c ++ d) =
                    pre ++ pg_g :: post).
      { repeat rewrite <- app_assoc. exact Heq. }
      destruct (Hsplit pg_g (a ++ p ++ b ++ d) (c ++ d) pre post Hleft Hpre E)
        as [<- <-].
      assert (Hbefore : ~In pg_g (a ++ p ++ b)).
      { repeat apply no_in_app; try assumption.
        simpl. intros [H|H]; [discriminate|contradiction]. }
      specialize (IH (a ++ p ++ b) c Hbefore).
      assert (Ebefore : a ++ p ++ b ++ g ++ c = (a ++ p ++ b) ++ pg_g :: c).
      { repeat rewrite <- app_assoc. reflexivity. }
      specialize (IH Ebefore).
      repeat rewrite count_occ_app in *.
      simpl in *. lia. }
  intros _ Hgx _ Hgy _ _ Hder.
  specialize (Hbalance (x ++ p ++ y ++ g ++ z) Hder (x ++ p ++ y) z).
  assert (Hpre : ~In pg_g (x ++ p ++ y)).
  { repeat apply no_in_app; try assumption.
    simpl. intros [H|H]; [discriminate|contradiction]. }
  assert (E : x ++ p ++ y ++ g ++ z = (x ++ p ++ y) ++ pg_g :: z).
  { repeat rewrite <- app_assoc. reflexivity. }
  specialize (Hbalance Hpre E).
  repeat rewrite count_occ_app in Hbalance. simpl in Hbalance.
  destruct (decidable_eq pg_p pg_d) as [Hbad|_]; [discriminate|lia].
Qed.
