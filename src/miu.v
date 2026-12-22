From Stdlib Require Import Utf8 List.

(* 1. DEFINITIONS *)

Inductive miu_symbol : Type :=
| miu_M : miu_symbol
| miu_I : miu_symbol
| miu_U : miu_symbol.

Abbreviation M := (cons miu_M nil).
Abbreviation I := (cons miu_I nil).
Abbreviation U := (cons miu_U nil).

Definition miu_string := list miu_symbol.

Inductive system_miu : miu_string → Prop :=
| init : system_miu (M ++ I)
| I_gives_U (x : miu_string) : system_miu (x ++ I) → system_miu (x ++ I ++ U)
| M_doubles (x : miu_string) : system_miu (M ++ x) → system_miu (M ++ x ++ x)
| III_collapses_U (x z : miu_string) : system_miu (x ++ I ++ I ++ I ++ z) → system_miu (x ++ U ++ z)
| UU_deletes (x z : miu_string) : system_miu (x ++ U ++ U ++ z) → system_miu (x ++ z)
.







(* 2. FIRST EXAMPLES *)

Lemma miu_miuiu : system_miu (M ++ I ++ U) → system_miu (M ++ I ++ U ++ I ++ U).
Proof.
    intros h.
    assert (h2 : (M ++ I ++ U ++ I ++ U) = (M ++ (I ++ U) ++ (I ++ U))).
    {
        simpl. reflexivity.   
    }
    rewrite h2. apply M_doubles. exact h.
Qed.

Lemma mum_mumum : system_miu (M ++ U ++ M) → system_miu (M ++ U ++ M ++ U ++ M).
Proof.
    intros h.
    change (system_miu (M ++ (U ++ M) ++ (U ++ M))). 
    apply M_doubles. exact h.
Qed.

Lemma mu_muu : system_miu (M ++ U) → system_miu (M ++ U ++ U).
Proof.
    intros h.
    apply M_doubles. exact h.
Qed.

Notation "⊢ x" := (system_miu x) (at level 51).

Lemma umiiimu_umumu : ⊢ (U ++ M ++ I ++ I ++ I ++ M ++ U) → ⊢ (U ++ M ++ U ++ M ++ U).
Proof.
    intro h.
    change (⊢ ((U ++ M) ++ U ++ (M ++ U))).
    apply III_collapses_U. simpl. simpl in h. exact h.
Qed.

Lemma uuu_u : ⊢ (U ++ U ++ U) → ⊢ U.
Proof.
    intro h. change (⊢ (nil ++ U ++ nil)). apply UU_deletes. simpl. simpl in h. exact h.
Qed.








(* 3. Cannot build MU ? *)


Definition no_mu_PROP : Prop := 
    ~ ⊢ (M ++ U).


From Stdlib Require Import Arith Lia.


Check count_occ.

Lemma decidable_eq (s t : miu_symbol) : {s = t} + {s <> t}.
Proof.
    destruct s, t ; [
        left; reflexivity 
        | right; discriminate
        | right; discriminate
        | right; discriminate
        | left; reflexivity
        | right; discriminate
        | right; discriminate
        | right; discriminate
        | left; reflexivity
    ].
Defined.

Lemma count_I (x : miu_string) : 
    ⊢ x → ∃ (k l : nat), count_occ decidable_eq x miu_I + 3 * l =  (2 ^ k).
Proof.
    intro h. induction h.
    - exists 0 ; exists 0. simpl. reflexivity.
    - destruct IHh as [k0 [l0 h0]]. exists k0 ; exists l0.
      rewrite app_assoc. rewrite count_occ_app. simpl. lia.
    - destruct IHh as [k0 [l0 h0]]. exists (S k0); exists (2*l0). simpl. rewrite count_occ_app. 
      rewrite count_occ_app in h0. simpl in *. lia.
    - destruct IHh as [k0 [l0 h0]]. exists k0; exists (S l0). 
      rewrite count_occ_app in h0. 
      assert (heq : I ++ I ++ I ++ z = (I ++ I ++ I) ++ z).
      {reflexivity. }
      rewrite heq in h0. rewrite count_occ_app in h0. simpl in h0.
      rewrite count_occ_app. rewrite count_occ_app. simpl. lia.
    - destruct IHh as [k0 [l0 h0]]. exists k0; exists l0. rewrite count_occ_app in h0.
      rewrite count_occ_app in h0. rewrite count_occ_app in h0. simpl in h0. rewrite count_occ_app. 
      lia.
Qed.

Lemma pow2_mod3 (k : nat) :
  exists q, 2 ^ k = 3 * q + 1 \/ 2 ^ k = 3 * q + 2.
Proof.
  induction k as [| k [q [H | H]]].
  - exists 0. left. reflexivity.
  - exists (2 * q). right. rewrite Nat.pow_succ_r', H. lia.
  - exists (2 * q + 1). left. rewrite Nat.pow_succ_r', H. lia.
Qed.

Lemma count_I_is_nonzero : ∀ (c k l : nat), c + 3*l = 2^k → c <> 0.
Proof.
    intros. intro h. destruct (pow2_mod3 k) as [q [Hq | Hq]]; lia.
Qed.

Theorem no_mu : no_mu_PROP.
Proof.
    intro habs.
    destruct (count_I (M ++ U) habs) as [x [l H]].
    apply (count_I_is_nonzero (count_occ decidable_eq (M ++ U) miu_I) x l H). simpl. reflexivity.
Qed.





(* 4. APPENDIX - Unused code *)

Lemma word_is_Mx : 
    ∀ x : miu_string, ⊢ x → 
        ∃ y : miu_string,
            x = M ++ y ∧ ~ (In miu_M y).
Proof.
    intros. induction H.
    - exists (I). split.
        + reflexivity.
        + simpl. intro h. destruct h.
            * discriminate.
            * exact H.
    - destruct IHsystem_miu as [y [hy hIn_M_y]].
      exists (y ++ U). split.
        + Check app_assoc. rewrite (app_assoc x I U). rewrite hy. simpl. reflexivity.
        + intro h. apply in_app_or in h. destruct h as [h1 | h2].
            * apply hIn_M_y. exact h1.
            * inversion h2.
            {discriminate. } {inversion H0. }
    - destruct IHsystem_miu as [y [hy hIn_M_y]].
      assert (heq : y = x). 
      {
         apply app_inv_head in hy. symmetry. exact hy.
      }
     exists (x ++ x). split.
        + reflexivity.
        + intro h. apply in_app_or in h. destruct h as [h1 | h2].
            * apply hIn_M_y. rewrite heq. exact h1.
            * apply hIn_M_y. rewrite heq. exact h2.
    - destruct IHsystem_miu as [y [hy hIn_M_y]]. simpl in hy.
      assert (H2 : ∃ y1 : miu_string, x = miu_M :: y1).
      {
        destruct x as [| a x'].
        - simpl in hy. discriminate hy.
        - simpl in hy. exists x'.
          induction x'.
          + inversion hy. reflexivity.
          + inversion hy. reflexivity.
      }
      destruct H2 as [y1 hy1].
      exists (y1 ++ U ++ z). 
      split.
      + induction y1.
        * simpl. rewrite hy1. simpl. reflexivity.
        * rewrite hy1. simpl. reflexivity.
      + intro hIn_M_y1Uz.
        Check in_app_or.
        pose (h_in' := in_app_or y1 (U ++ z) miu_M hIn_M_y1Uz).
        destruct h_in' as [h1 | h2].
        * rewrite hy1 in hy. assert (hn : In miu_M y).
          {
            simpl in hy. injection hy as hy. rewrite<- hy. apply in_or_app. left. exact h1.
          }
          apply hIn_M_y. exact hn.
        * apply hIn_M_y. rewrite hy1 in hy. injection hy as hy. rewrite<- hy. apply in_or_app. right.
          change (In miu_M ((I ++ I ++ I) ++ z)). apply in_or_app. right. apply in_app_or in h2.
          destruct h2 as [h3 | h4].
          { exfalso. simpl in h3. destruct h3. { discriminate. } { assumption. }         
          } exact h4.
    - destruct IHsystem_miu as [y0 [hy0 hy0']]. destruct x as [| a x'].
        + simpl in hy0. discriminate.
        + simpl in hy0. injection hy0 as -> <-. exists (x' ++ z). split; [reflexivity |].
          Check in_app_iff. rewrite in_app_iff in *. simpl in *. tauto.  
Qed.

