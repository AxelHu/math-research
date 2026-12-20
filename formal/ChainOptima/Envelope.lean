import ChainOptima.Controlled
import Mathlib.Tactic.Ring

/-! One vanishing envelope controls the entire unit ball of every
restriction of a finite-dimensional real span. The construction uses
elimination at a single evaluation point at each step. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} {P : Set (Finset α)} {A : Set α} {S : Finset ι} {W : ι → α → ℝ} {i : ι}

def spanValue (S : Finset ι) (W : ι → α → ℝ) (a : ι → ℝ) (x : α) :=
  ∑ j ∈ S, a j * W j x

def project (W : ι → α → ℝ) (p : α) (z : α → ℝ) (j : ι) (x : α) :=
  W j x - W j p * z x

theorem project_sum (hi : i ∉ S) {p : α} {z : α → ℝ} (hz : ∀ x, W i x = W i p * z x)
    (a : ι → ℝ) (x : α) :
    spanValue S (project W p z) a x =
      spanValue (insert i S) W a x - spanValue (insert i S) W a p * z x := by
  unfold spanValue project
  rw [Finset.sum_insert hi,Finset.sum_insert hi,add_mul]
  simp only [mul_sub, Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]
  rw [hz x]
  ring

def Enveloped (P : Set (Finset α)) (A : Set α) (S : Finset ι) (W : ι → α → ℝ) : Prop :=
  ∃ g : α → ℝ, Controlled P g ∧ ∀ (a : ι → ℝ) (M : ℝ), 0 ≤ M →
    (∀ x ∈ A, |spanValue S W a x| ≤ M) →
    ∀ x ∈ A, |spanValue S W a x| ≤ M * g x

theorem envelope_step {p : α} (hp : p ∈ A) (hi : i ∉ S)
    {z : α → ℝ} (hs : Controlled P z) (hz : ∀ x, W i x = W i p * z x)
    (he : Enveloped P A S (project W p z)) : Enveloped P A (insert i S) W := by
  obtain ⟨g,hg,h⟩ := he
  obtain ⟨C,hC,hz'⟩ := hs.small.bound
  have hc := add_nonneg zero_le_one hC
  refine ⟨fun x => (1+C)*g x + |z x|,(hg.scale (1+C)).add hs.abs,?_⟩
  intro a M hM hm x hx
  have hm' (y) (hy : y ∈ A) : |spanValue S (project W p z) a y| ≤ M * (1+C) := by
    rw [project_sum hi hz, mul_add, mul_one]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (hm y hy) (mul_le_mul (hm p hp) (hz' y) (abs_nonneg _) hM)
  have hb := h a _ (mul_nonneg hM hc) hm' x hx
  let f := spanValue (insert i S) W a
  calc
    |f x| = |spanValue S (project W p z) a x + f p * z x| := by
      rw [project_sum hi hz]
      exact congrArg abs (sub_add_cancel _ _).symm
    _ ≤ |spanValue S (project W p z) a x| + |f p * z x| := abs_add_le _ _
    _ ≤ M * (1+C)*g x + M*|z x| := by
      rw [abs_mul]
      exact add_le_add hb (mul_le_mul_of_nonneg_right (hm p hp) (abs_nonneg _))
    _ = M * ((1+C)*g x + |z x|) := by ring

theorem envelope (A : Set α) (S : Finset ι) (hw : ∀ i, Controlled P (W i)) :
    Enveloped P A S W := by
  induction S using Finset.induction_on generalizing W with
  | empty =>
    refine ⟨_,Controlled.zero,?_⟩
    simp [spanValue]
  | @insert i S hi ih =>
    by_cases hp : ∃ p ∈ A, W i p ≠ 0
    · obtain ⟨p,hp,hn⟩ := hp
      let z := fun x => (W i p)⁻¹ * W i x
      have hz : Controlled P z := (hw i).scale _
      have hs (x) : W i x = W i p * z x := (mul_inv_cancel_left₀ hn _).symm
      exact envelope_step hp hi hz hs
        (ih (W := project W p z) fun j => (hw j).sub (hz.scale _))
    push Not at hp
    obtain ⟨g,hg,h⟩ := ih hw
    refine ⟨g,hg,?_⟩
    intro a M hM hm x hx
    have he (y) (hy : y ∈ A) : spanValue (insert i S) W a y = spanValue S W a y := by
      simp [spanValue,hi,hp y hy]
    rw [he x hx]
    exact h a M hM (fun y hy => (congrArg abs (he y hy)).symm.trans_le (hm y hy)) x hx

theorem span_controlled (S : Finset ι) (hw : ∀ i, Controlled P (W i)) (a : ι → ℝ) :
    Controlled P (spanValue S W a) := by
  induction S using Finset.induction_on with
  | empty => simpa only [spanValue,Finset.sum_empty] using (Controlled.zero (P := P))
  | @insert i S hi ih =>
    have he : spanValue (insert i S) W a = fun x => a i * W i x + spanValue S W a x := by
      funext x
      rw [spanValue,Finset.sum_insert hi]
      rfl
    rw [he]
    exact ((hw i).scale (a i)).add ih

end ChainOptima
