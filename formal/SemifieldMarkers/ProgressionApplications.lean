import SemifieldMarkers.ProgressionAverage
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

namespace SemifieldMarkers.Progressions

open Finset MvPolynomial
open scoped BigOperators

variable {p a b : ℕ} [Fact p.Prime]

/-- Vary the upper midpoint along a prime-linear step; the constant
translation represents the current midpoint. -/
noncomputable def onLine (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (P : MvPolynomial (Fin a) (ZMod p)) :=
  pullbackPoly L (translatePoly (-x) P)

theorem onLine_eval (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (P : MvPolynomial (Fin a) (ZMod p)) (v : Vec p b) :
    eval v (onLine x L P) = eval (x+L v) P := by
  rw [onLine,pullback_eval,translate_eval,sub_neg_eq_add,add_comm]

theorem onLine_degree (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (P : MvPolynomial (Fin a) (ZMod p)) :
    (onLine x L P).totalDegree ≤ P.totalDegree :=
  (pullback_degree _ _).trans (translate_degree _ _)

noncomputable def filterTest (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (T : MvPolynomial (Fin a) (ZMod p)) :=
  onLine x L T - C (eval x T)

noncomputable def labelTest (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (B : MvPolynomial (Fin a) (ZMod p)) :=
  onLine x L B - onLine x (-L) B

theorem filterTest_eval (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (P : MvPolynomial (Fin a) (ZMod p)) (v : Vec p b) :
    eval v (filterTest x L P) = eval (x+L v) P - eval x P := by
  simp only [filterTest,map_sub,onLine_eval,eval_C]

theorem labelTest_eval (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (P : MvPolynomial (Fin a) (ZMod p)) (v : Vec p b) :
    eval v (labelTest x L P) = eval (x+L v) P - eval (x-L v) P := by
  rw [labelTest,map_sub,onLine_eval,onLine_eval,LinearMap.neg_apply,← sub_eq_add_neg]

theorem filterTest_degree (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (P : MvPolynomial (Fin a) (ZMod p)) :
    (filterTest x L P).totalDegree ≤ P.totalDegree := by
  exact (totalDegree_sub _ _).trans (max_le (onLine_degree _ _ _) (by simp))

theorem labelTest_degree (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (P : MvPolynomial (Fin a) (ZMod p)) :
    (labelTest x L P).totalDegree ≤ P.totalDegree := by
  exact (totalDegree_sub _ _).trans (max_le (onLine_degree _ _ _) (onLine_degree _ _ _))

abbrev MarkIndex (t s : ℕ) := Fin t ⊕ (Fin t ⊕ Fin s)

noncomputable def allMarks {t s : ℕ} (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (Theta : Fin t → MvPolynomial (Fin a) (ZMod p))
    (Psi : Fin s → MvPolynomial (Fin a) (ZMod p)) :
    MarkIndex t s → MvPolynomial (Fin b) (ZMod p)
  | .inl i => filterTest x L (Theta i)
  | .inr (.inl i) => filterTest x (-L) (Theta i)
  | .inr (.inr i) => labelTest x L (Psi i)

theorem allMarks_zero {t s : ℕ} (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (Theta : Fin t → MvPolynomial (Fin a) (ZMod p))
    (Psi : Fin s → MvPolynomial (Fin a) (ZMod p)) (i : MarkIndex t s) :
    eval 0 (allMarks x L Theta Psi i) = 0 := by
  rcases i with i | (i | i) <;>
    simp only [allMarks,filterTest_eval,labelTest_eval,map_zero,add_zero,sub_zero,sub_self]

theorem allMarks_budget {t s : ℕ} (d : ℕ) (x : Vec p a)
    (L : Vec p b →ₗ[ZMod p] Vec p a)
    (Theta : Fin t → MvPolynomial (Fin a) (ZMod p))
    (Psi : Fin s → MvPolynomial (Fin a) (ZMod p))
    (hTheta : ∀ i, (Theta i).totalDegree ≤ d)
    (hPsi : ∀ i, (Psi i).totalDegree ≤ d) :
    (∑ i, (allMarks x L Theta Psi i).totalDegree) ≤ d*(2*t+s) := by
  have h (i : MarkIndex t s) : (allMarks x L Theta Psi i).totalDegree ≤ d := by
    rcases i with i | (i | i)
    · exact (filterTest_degree _ _ _).trans (hTheta i)
    · exact (filterTest_degree _ _ _).trans (hTheta i)
    · exact (labelTest_degree _ _ _).trans (hPsi i)
  calc
    _ ≤ ∑ _ : MarkIndex t s, d := sum_le_sum (fun i _ => h i)
    _ = _ := by simp [Finset.sum_const,MarkIndex,Fintype.card_sum]; ring

theorem allMarks_ev {t s : ℕ} (x : Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (Theta : Fin t → MvPolynomial (Fin a) (ZMod p))
    (Psi : Fin s → MvPolynomial (Fin a) (ZMod p)) (v : Vec p b) :
    (∀ i, eval v (allMarks x L Theta Psi i) = 0) ↔
      (∀ i, eval (x+L v) (Theta i) = eval x (Theta i)) ∧
      (∀ i, eval (x-L v) (Theta i) = eval x (Theta i)) ∧
      (∀ i, eval (x+L v) (Psi i) = eval (x-L v) (Psi i)) := by
  simp only [Sum.forall,allMarks,filterTest_eval,labelTest_eval,LinearMap.neg_apply,
    ← sub_eq_add_neg,sub_eq_zero]

omit [Fact p.Prime] in
/-- The generating-function estimate used to make the loss small.
The inequality is kept multiplied by the positive factor z^k. -/
theorem marked_monomial_gf (u k : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (Fintype.card (BoundedCode p u k) : ℝ) * z^k ≤ (∑ j : Fin p, z^j.val)^u := by
  classical
  let f : (Fin u → Fin p) → ℝ := fun g => z ^ (∑ i, (g i).val)
  have sumAll : (∑ g, f g) = (∑ j : Fin p, z^j.val)^u := by
    simp only [f,← Finset.prod_pow_eq_pow_sum]
    symm
    rw [Finset.sum_pow']
    simp
  have hsub : (∑ g : BoundedCode p u k, f g.val) ≤ ∑ g, f g := by
    have hle (g : Fin u → Fin p) : 0 ≤ f g := pow_nonneg hz _
    let P := fun g : Fin u → Fin p => (∑ i, (g i).val) ≤ k
    change (∑ g : Subtype P, f g.val) ≤ ∑ g, f g
    have hp (x : Fin u → Fin p) : x ∈ Finset.univ.filter P ↔ P x := by simp
    rw [← Finset.sum_subtype (Finset.univ.filter P) hp f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hle i)
  calc
    _ = ∑ _ : BoundedCode p u k, z^k := by simp
    _ ≤ ∑ g : BoundedCode p u k, f g.val :=
      sum_le_sum (fun g _ => pow_le_pow_of_le_one hz hz1 g.property)
    _ ≤ ∑ g, f g := hsub
    _ = _ := sumAll


/-- Actual progression tests in the finite bound: the two moved upper
centres retain their original filter values, and their labels agree. -/
def MatchingMark {t s : ℕ} (S : Set (Vec p b))
    (X : S → Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (Theta : Fin t → MvPolynomial (Fin a) (ZMod p))
    (Psi : Fin s → MvPolynomial (Fin a) (ZMod p)) (x : S) (v : Vec p b) : Prop :=
  v ≠ 0 ∧ (x.val+v) ∈ S ∧ (x.val-v) ∈ S ∧
    (∀ i, eval (X x+L v) (Theta i) = eval (X x) (Theta i)) ∧
    (∀ i, eval (X x-L v) (Theta i) = eval (X x) (Theta i)) ∧
    (∀ i, eval (X x+L v) (Psi i) = eval (X x-L v) (Psi i))

def LineMatches {t s : ℕ} (S : Set (Vec p b))
    (X : S → Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (Theta : Fin t → MvPolynomial (Fin a) (ZMod p))
    (Psi : Fin s → MvPolynomial (Fin a) (ZMod p)) :=
  {z : S × Vec p b // MatchingMark S X L Theta Psi z.1 z.2}

theorem line_marked_count {t s u : ℕ} (d : ℕ) (S : Set (Vec p b)) [Fintype S]
    (X : S → Vec p a) (L : Vec p b →ₗ[ZMod p] Vec p a)
    (Theta : Fin t → MvPolynomial (Fin a) (ZMod p))
    (Psi : Fin s → MvPolynomial (Fin a) (ZMod p))
    (hTheta : ∀ i, (Theta i).totalDegree ≤ d) (hPsi : ∀ i, (Psi i).totalDegree ≤ d)
    (hu : 1 ≤ u) (hub : u ≤ b) :
    ((p:ℚ)^b-1)/((p:ℚ)^u-1) *
      ((Fintype.card S : ℚ) - (p:ℚ)^b/(p:ℚ)^u * (progressionCap p u (d*(2*t+s)) : ℚ)) ≤
        (Nat.card (LineMatches S X L Theta Psi) : ℚ) := by
  let R := fun x : S => allMarks (X x) L Theta Psi
  have h := progression_count (d*(2*t+s)) S R
    (fun x => allMarks_zero (X x) L Theta Psi)
    (fun x => allMarks_budget d (X x) L Theta Psi hTheta hPsi) hu hub
  have e : Survivors S R ≃ LineMatches S X L Theta Psi := by
    apply Equiv.subtypeEquivRight
    intro z
    change (_ ∧ _ ∧ _ ∧ ∀ i, eval z.2 (allMarks (X z.1) L Theta Psi i)=0) ↔
      MatchingMark S X L Theta Psi z.1 z.2
    rw [allMarks_ev]
    rfl
  simpa only [Nat.card_congr e] using h

/-- Sum the estimates for finite classes and count them in a single
target when the classes produce pairwise distinct ordered differences.
The partition of the centres and the Fourier estimate can be supplied
independently of this degree/counting part. -/
theorem sum_line_marked_count {χ : Type*} [Fintype χ] {t s u : ℕ} (d : ℕ)
    (S : χ → Set (Vec p b)) [∀ c, Fintype (S c)]
    (X : (c : χ) → S c → Vec p a) (L : χ → (Vec p b →ₗ[ZMod p] Vec p a))
    (Theta : Fin t → MvPolynomial (Fin a) (ZMod p))
    (Psi : Fin s → MvPolynomial (Fin a) (ZMod p))
    (hTheta : ∀ i, (Theta i).totalDegree ≤ d) (hPsi : ∀ i, (Psi i).totalDegree ≤ d)
    (hu : 1 ≤ u) (hub : u ≤ b)
    {T : Type*} [Fintype T]
    (go : (Σ c : χ, LineMatches (S c) (X c) (L c) Theta Psi) → T)
    (hgo : Function.Injective go) :
    ((p:ℚ)^b-1)/((p:ℚ)^u-1) *
      ((∑ c, (Fintype.card (S c) : ℚ)) -
        (Fintype.card χ : ℚ) *((p:ℚ)^b/(p:ℚ)^u * (progressionCap p u (d*(2*t+s)) : ℚ))) ≤
        (Fintype.card T : ℚ) := by
  classical
  let Q := ((p:ℚ)^b-1)/((p:ℚ)^u-1)
  let K := (p:ℚ)^b/(p:ℚ)^u * (progressionCap p u (d*(2*t+s)) : ℚ)
  let F := fun c : χ => LineMatches (S c) (X c) (L c) Theta Psi
  letI (c : χ) : Fintype (F c) := by
    dsimp only [F,LineMatches]
    exact Fintype.ofFinite _
  have hCard : Fintype.card (Σ c : χ, F c) ≤ Fintype.card T :=
    Fintype.card_le_of_injective go hgo
  have hSum (c : χ) : Q*((Fintype.card (S c) : ℚ)-K) ≤ (Fintype.card (F c) : ℚ) := by
    rw [Fintype.card_eq_nat_card (α := F c)]
    exact line_marked_count d (S c) (X c) (L c) Theta Psi hTheta hPsi hu hub
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset χ)) (fun c _ => hSum c)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have h' : (∑ c, (Fintype.card (F c) : ℚ)) ≤ (Fintype.card T : ℚ) := by
    rw [Fintype.card_sigma] at hCard
    exact_mod_cast hCard
  exact h.trans h'

end SemifieldMarkers.Progressions
