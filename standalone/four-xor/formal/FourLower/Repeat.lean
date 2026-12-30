module

public import FourLower.Distribution

@[expose] public section

/-!
# Explicit sign tests after repeated XOR

The supremum over sign tests is a finite maximum. For each joint law
we obtain four genuine sign functions with correlation at least one
eighth of the single-copy uniform complex bias.
-/

noncomputable section

namespace FourLower

open Finset FourAnalysis FourGame
open scoped BigOperators ComplexConjugate

variable {X W I : Type*}

theorem signs_encoded (a : W → Bool) : Signs (sign ∘ a) := by
  intro x
  cases h : a x <;> simp [h,sign]

theorem signs_encode {a : W → ℂ} (ha : Signs a) : ∃ b : W → Bool, a = sign ∘ b := by
  classical
  refine ⟨fun w => if a w = 1 then false else true, ?_⟩
  funext w
  rcases ha w with he|he <;> norm_num [he,sign]

theorem signs_repeated [Fintype I] {Q : X → ℂ} (hs : Signs Q) :
    Signs (repeated I Q) := by
  intro x
  have hh (J : Finset I) : (∏ i ∈ J, Q (x i)) = 1 ∨ (∏ i ∈ J, Q (x i)) = -1 := by
    classical
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      rw [prod_insert hi]
      rcases hs (x i) with h|h <;> rcases ih with he|he <;> simp [h,he]
  exact hh univ

variable [AddCommGroup X] [AddCommGroup W] [Fintype X] [Fintype W]
    (A B R S : X →+ W)

theorem sign_max (q : X → ℂ) :
    ∃ a b r s : W → ℂ, Signs a ∧ Signs b ∧ Signs r ∧ Signs s ∧
      bias A B R S q a b r s = signBias A B R S q := by
  classical
  let val := fun u : (W → Bool) × (W → Bool) × (W → Bool) × (W → Bool) =>
    bias A B R S q (sign ∘ u.1) (sign ∘ u.2.1) (sign ∘ u.2.2.1) (sign ∘ u.2.2.2)
  obtain ⟨⟨a,b,r,s⟩,_,he⟩ := exists_max_image univ val univ_nonempty
  refine ⟨_,_,_,_,signs_encoded a,signs_encoded b,signs_encoded r,signs_encoded s,?_⟩
  apply le_antisymm (le_sign _ _ _ _ _ (signs_encoded a) (signs_encoded b)
    (signs_encoded r) (signs_encoded s))
  apply csSup_le (values_nonempty A B R S q constant_signs)
  rintro _ ⟨f,g,j,k,hf,hg,hj,hk,rfl⟩
  obtain ⟨f',rfl⟩ := signs_encode hf
  obtain ⟨g',rfl⟩ := signs_encode hg
  obtain ⟨j',rfl⟩ := signs_encode hj
  obtain ⟨k',rfl⟩ := signs_encode hk
  exact he (f',g',j',k') (mem_univ _)

variable {A B R S} {q : X → Angle}
    [Fintype I] [Nonempty I] [DecidableEq I]

theorem repeated_sign_bound (h : LocalDefect A B R S q) (hs : Signs (cis ∘ q))
    {μ : (I → X) → ℝ} (hm : ∑ x, μ x = 1) :
    complexBias A B R S (cis ∘ q) / 8 ≤
      signBias (copies I A) (copies I B) (copies I R) (copies I S)
        (weighted μ (repeated I (cis ∘ q))) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8),mul_comm]
  exact (arbitrary_law h hm).trans
    (complex_le_eight _ _ _ _ _ (weighted_real μ (signs_repeated hs)))

theorem repeated_witness (h : LocalDefect A B R S q) (hs : Signs (cis ∘ q))
    {μ : (I → X) → ℝ} (hm : ∑ x, μ x = 1) :
    ∃ a b r s : (I → W) → ℂ, Signs a ∧ Signs b ∧ Signs r ∧ Signs s ∧
      complexBias A B R S (cis ∘ q) / 8 ≤
        ‖∑ x, (μ x : ℂ) * (a (copies I A x) * (repeated I (cis ∘ q) x *
          (b (copies I B x) * (r (copies I R x) * s (copies I S x)))))‖ := by
  have hb := repeated_sign_bound h hs hm
  obtain ⟨a,b,r,s,ha,hb',hr,hs',he⟩ := sign_max (copies I A) (copies I B)
    (copies I R) (copies I S) (weighted μ (repeated I (cis ∘ q)))
  rw [← he,weighted_bias] at hb
  exact ⟨a,b,r,s,ha,hb',hr,hs',hb⟩

variable {G : Type*} [AddCommGroup G] [Fintype G] {T : Table G}

theorem phase_repetition (P : T.Phases) (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I] :
    let A := T.read 0
    let B := T.read 1
    let R := T.read 2
    let S := T.read 3
    let s := cis ∘ P.target
    complexBias (copies I A) (copies I B) (copies I R) (copies I S) (repeated I s) =
      complexBias A B R S s ∧
    ∀ μ : (I → G × G) → ℝ, (∑ x, μ x) = 1 →
      complexBias A B R S s / 8 ≤
        signBias (copies I A) (copies I B) (copies I R) (copies I S) (weighted μ (repeated I s)) :=
  ⟨(target_defect P).repeated_exact I,
    fun _ hm => repeated_sign_bound (target_defect P) P.target_binary hm⟩

end FourLower
