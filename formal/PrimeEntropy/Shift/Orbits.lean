import PrimeEntropy.Shift.Strengthening

/-!
# Applying a cyclic estimate to every orbit

A translation permutes each orbit cyclically. Conditional entropy inside
the orbits satisfies the same affine inequality as on one cycle.
The orbit masses are unchanged, so a slope at most one suffices.
-/

noncomputable section

open Real Finset EntropySubgroups.Section PrimeEntropy.Tail

namespace PrimeEntropy.Shift

variable {α : Type*} [Fintype α] {n : ℕ} [NeZero n] {θ s c : ℝ}

/-- A line valid on all probability laws on one cycle. -/
def CyclicLine (n : ℕ) [NeZero n] (θ s c : ℝ) : Prop :=
  ∀ P : ZMod n → ℝ, IsLaw P → s * H P + c ≤ H (mix θ P (shiftOne P))

theorem line_scaled (hline : CyclicLine n θ s c) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    {A : ZMod n → ℝ} (hA : ∀ i, 0 ≤ A i) :
    s * Φ A + c * (∑ i, A i) ≤ Φ (mix θ A (shiftOne A)) := by
  let m := ∑ i, A i
  have hm : 0 ≤ m := sum_nonneg fun i _ => hA i
  rcases hm.eq_or_lt with he | h
  · have hz := zero_of_sum_zero hA he.symm
    simp [Φ,mix,shiftOne,hz]
  let p := fun i => A i / m
  have hp : IsLaw p := by
    refine ⟨fun i => div_nonneg (hA i) h.le, ?_⟩
    simp only [p, ← sum_div]
    exact div_self h.ne'
  have he : A = fun i => m * p i := by
    funext i
    exact (mul_div_cancel₀ _ h.ne').symm
  have hf : mix θ A (shiftOne A) = fun i => m * mix θ p (shiftOne p) i := by
    funext i
    rw [he]
    unfold mix shiftOne
    ring
  change s * Φ A + c * m ≤ _
  rw [hf, Φ_scale, Φ_eq_H (mix_isLaw hp (shiftOne_isLaw hp) hθ hθ'), he, Φ_scale, Φ_eq_H hp]
  linarith only [mul_le_mul_of_nonneg_left (hline p hp) h.le]

private theorem disintegrate (A : α × ZMod n → ℝ) :
    Φ A = Φ (fun j => ∑ i, A (j,i)) + ∑ j, Φ (fun i => A (j,i)) := by
  simp only [Φ,Fintype.sum_prod_type,sum_sub_distrib]
  ring

/-- A simultaneous unit shift within disjoint cycles. -/
def orbitMix (θ : ℝ) (A : α × ZMod n → ℝ) (x : α × ZMod n) : ℝ :=
  (1-θ)*A x + θ*A (x.1,x.2-1)

/-- A homogeneous shift inequality including all fully occupied orbits. -/
theorem line_orbits (hline : CyclicLine n θ s c) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hs : s ≤ 1) {A : α × ZMod n → ℝ} (hA : ∀ i, 0 ≤ A i) :
    s * Φ A + c * (∑ i, A i) ≤ Φ (orbitMix θ A) := by
  have hm (j : α) : (∑ i, orbitMix θ A (j,i)) = ∑ i, A (j,i) := by
    have he : (∑ i, A (j,i-1)) = ∑ i, A (j,i) :=
      Equiv.sum_comp (Equiv.subRight 1) (fun i => A (j,i))
    simp only [orbitMix,sum_add_distrib,← mul_sum,he]
    ring
  have h : ∀ j : α, s * Φ (fun i => A (j,i)) + c * (∑ i, A (j,i)) ≤
      Φ (fun i => orbitMix θ A (j,i)) :=
    fun j => line_scaled hline hθ hθ' (A := fun i => A (j,i)) (fun i => hA _)
  have hsum := sum_le_sum (s := univ) (fun j _ => h j)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hsum
  rw [disintegrate A,disintegrate (orbitMix θ A),Fintype.sum_prod_type]
  simp only [hm]
  have hz := Φ_nonneg (W := fun j => ∑ i, A (j,i))
    (fun _ => sum_nonneg fun _ _ => hA _)
  linarith only [hsum,mul_le_of_le_one_left hz hs]

theorem orbit_combined (hn : 4 ≤ n) (hθ : 0 < θ) (hθ' : θ < 1/2)
    {r w β σ m : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 2*θ*(1-θ))
    (hσ : σ ≤ gerberSlope θ r) (hc : c ≤ gerberOffset θ r)
    (hline : w*c ≤ (1-w)*2*β*m) {A : α × ZMod n → ℝ} (hA : ∀ i, 0 ≤ A i) :
    (1-w*(1-σ)) * Φ A + (2*w*c - (1-w)*β*m^2) * (∑ i, A i) ≤ Φ (orbitMix θ A) := by
  have hs : σ ≤ 1 := hσ.trans (gerberSlope_lt_one hθ hθ' hr hr').le
  refine line_orbits ?_ hθ.le (by linarith) (sub_le_self _ (mul_nonneg hw (sub_nonneg.mpr hs))) hA
  exact fun _ hP => shiftOne_combined hn hP hθ hθ' hr hr' hw hw' hβ hβ' hσ hc hline

end PrimeEntropy.Shift
