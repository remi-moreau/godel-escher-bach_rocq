From Stdlib Require Import Utf8.

Inductive miu_string : Type :=
| empty_chain : miu_string
| M : miu_string
| I : miu_string
| U : miu_string
| conca : miu_string → miu_string → miu_string.

Notation "x ++ y" := (conca x y) (at level 60). 
(* implicitly left associative *)

Inductive miu_eq : miu_string → miu_string → Prop :=
| assoc (x y z : miu_string) : miu_eq ((x ++ y) ++ z) (x ++ (y ++ z))
| refl (x : miu_string) : miu_eq x x
| sym (x y : miu_string) : miu_eq x y → miu_eq y x
| trans (x y z : miu_string) : miu_eq x y → miu_eq y z → miu_eq x z
| growth (x x' y y' : miu_string) : miu_eq x x' → miu_eq y y' → miu_eq (x ++ y) (x' ++ y').

Lemma miu_eq_growth (x y z : miu_string) : miu_eq y z → miu_eq (x ++ y) (x ++ z).
Proof.
    intros.
    apply (growth x x y z).
    - apply refl.
    - exact H.
Qed. 


Inductive system_miu : miu_string → Prop :=
| init : system_miu (M ++ I)
| I_gives_U (x : miu_string) : system_miu (x ++ I) → system_miu (x ++ I ++ U)
| M_doubles (x : miu_string) : system_miu (M ++ x) → system_miu (M ++ x ++ x)
| reassoc (x y : miu_string) : miu_eq x y → system_miu x → system_miu y.

Lemma ex1 : system_miu (M ++ I ++ U) → system_miu (M ++ I ++ U ++ I ++ U).
Proof.
    intros.
    Set Printing Parentheses.
    assert (H2 : miu_eq ((M ++ (I ++ (U ++ (I ++ U))))) (M ++ (I ++ U) ++ (I ++ U))).
    {
        assert (H3 : miu_eq ((I ++ U) ++ (I ++ U)) (I ++ (U ++ (I ++ U)))).
        {
            constructor.
        }
        apply growth.
        - exact (refl M).
        - pose (x := (I ++ (U ++ (I ++ U)))).
          pose (y := ((I ++ U) ++ (I ++ U))).        
        exact (sym y x H3).
    }
    pose (x := (M ++ (I ++ (U ++ (I ++ U))))).
    pose (y := (M ++ ((I ++ U) ++ (I ++ U)))).
    apply (reassoc y x (sym x y H2)).
    apply M_doubles. exact H.
Qed.

