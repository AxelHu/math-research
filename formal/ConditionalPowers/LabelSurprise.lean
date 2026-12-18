import ConditionalPowers.EntropyFromLabels
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Label surprisals are uniformly bounded at a fixed block length
when every nonzero child mass has a fixed positive lower bound.
The conditional mean information is exactly the entropy of the
measured label distribution. -/
noncomputable section
namespace ConditionalPowers.LabelSurprise
open Finset Real EntropyFromLabels
variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem label_mass_bounds (p : Ω→ℝ) (f : Ω→I) (hp : ∀ i,0≤p i)
    (h1 : ∑ i,p i=1) (i : I) : 0≤labelMass p f i ∧ labelMass p f i≤1 := by
  unfold labelMass
  refine ⟨Finset.sum_nonneg (fun _ _=>by split <;> simp [hp]),?_⟩
  calc
    _ ≤ ∑ i,p i := Finset.sum_le_sum fun x _=>by split <;> simp [hp]
    _ = _ := h1

omit [Fintype I] in
theorem label_surprise_bounded (p : Ω→ℝ) (f : Ω→I)
    (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1)
    {a : ℝ} (ha : 0<a) (ha1 : a≤1) (hA : ∀ i,p i≠0→a≤p i) (i : I) :
    0≤ -log (labelMass p f i) ∧ -log (labelMass p f i)≤ -log a := by
  have H := label_mass_bounds p f hp h1 i
  refine ⟨neg_nonneg.mpr (log_nonpos H.1 H.2),?_⟩
  by_cases hQ : labelMass p f i=0
  · simpa only [hQ,log_zero,neg_zero,neg_nonneg] using log_nonpos ha.le ha1
  · have ex : ∃ w, f w=i ∧ p w≠0 := by
      by_contra! h
      apply hQ
      unfold labelMass
      apply Finset.sum_eq_zero
      intro w _
      by_cases hi : f w=i
      · simp [hi,h w hi]
      · simp [hi]
    obtain ⟨w,hw,hp'⟩ := ex
    have h : a≤labelMass p f i := by
      unfold labelMass
      refine (hA w hp').trans ?_
      have H := Finset.single_le_sum (s:=univ) (f:=fun x=>if f x=i then p x else 0)
        (fun x _=>by dsimp only; split <;> simp [hp]) (Finset.mem_univ w)
      simpa only [hw,if_true] using H
    exact neg_le_neg (log_le_log ha h)

theorem conditional_surprise_is_entropy (p : Ω→ℝ) (f : Ω→I) :
    (∑ w,p w*(-log (labelMass p f (f w))))=∑ i,sh (labelMass p f i) := by
  classical
  unfold sh
  have H : (∑ w,p w*(-log (labelMass p f (f w)))) =
      ∑ w,∑ i,(if f w=i then p w else 0)*(-log (labelMass p f i)) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single (f w)]
    · simp only [if_true]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [H,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  unfold labelMass
  ring

theorem child_surprise_centered_range (p : Ω→ℝ) (f : Ω→I)
    (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1)
    {a : ℝ} (ha : 0<a) (ha1 : a≤1) (hA : ∀ i,p i≠0→a≤p i)
    (w : Ω) :
    |(∑ i,sh (labelMass p f i))-(-log (labelMass p f (f w)))|≤ -log a := by
  have hD := label_surprise_bounded p f hp h1 ha ha1 hA
  have hLo : 0≤∑ i,sh (labelMass p f i) := by
    rw [← conditional_surprise_is_entropy p f]
    exact Finset.sum_nonneg fun w _=>mul_nonneg (hp w) (hD _).1
  have hHi : ∑ i,sh (labelMass p f i)≤ -log a := by
    rw [← conditional_surprise_is_entropy p f]
    calc
      _ ≤ ∑ w,p w*(-log a) := Finset.sum_le_sum fun w _=>mul_le_mul_of_nonneg_left (hD _).2 (hp w)
      _ = _ := by rw [← Finset.sum_mul,h1,one_mul]
  exact abs_le.mpr ⟨by linarith [(hD (f w)).2],by linarith [(hD (f w)).1]⟩

end ConditionalPowers.LabelSurprise
