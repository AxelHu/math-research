import DependentOverlaps.Reveal.Bits

/-!
A pairwise comparison of the weights of words differing in one position
suffices for random reveal. It is preserved under nonnegative finite sums.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

variable {ι α : Type*} [DecidableEq ι] {w : (ι → α) → ℝ} {q : α → ℝ} {δ : ℝ}

/-- Comparison with a single coordinate changed to either of two letters. -/
def PairBound (w : (ι → α) → ℝ) (q : α → ℝ) (δ : ℝ) : Prop :=
  ∀ (i : ι) (x : ι → α) (b c : α),
    δ * q b * w (Function.update x i c) ≤ q c * w (Function.update x i b)

theorem PairBound.mixture {κ : Type*} {t : Finset κ} {a : κ → ℝ}
    {f : κ → (ι → α) → ℝ} (ha : ∀ z ∈ t, 0 ≤ a z)
    (h : ∀ z ∈ t, PairBound (f z) q δ) :
    PairBound (fun x => ∑ z ∈ t, a z * f z x) q δ := by
  intro i x b c
  simp only [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [mul_left_comm, mul_left_comm (q c)]
  exact mul_le_mul_of_nonneg_left (h z hz i x b c) (ha z hz)

theorem PairBound.scale (h : PairBound w q δ) {Z : ℝ} (hZ : 0 < Z) :
    PairBound (fun x => w x / Z) q δ := by
  intro i x b c
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h i x b c) hZ.le

variable [Fintype ι] [Fintype α] [DecidableEq α]

theorem slice_singleton (w : (ι → α) → ℝ) (i : ι) (x : ι → α) (b : α) :
    slice w univ {i} x i b = w (Function.update x i b) := by
  rw [slice, fiber_update _ _ (mem_singleton_self i), erase_singleton,
    fiber_empty (mem_univ _), sum_singleton]

theorem mass_singleton (w : (ι → α) → ℝ) (i : ι) (x : ι → α) :
    mass w univ {i} x = ∑ b, w (Function.update x i b) := by
  simp_rw [← slice_singleton w i x, slice]
  exact (sum_fiberwise _ (fun y => y i) w).symm

theorem PairBound.conditional (h : PairBound w q δ) (hq : ∑ b, q b = 1)
    (i : ι) (x : ι → α) (hx : 0 < mass w univ {i} x) (b : α) :
    δ * q b ≤ slice w univ {i} x i b / mass w univ {i} x := by
  apply (le_div_iff₀ hx).mpr
  rw [mass_singleton, slice_singleton, mul_sum]
  calc
    _ ≤ ∑ c, q c * w (Function.update x i b) := sum_le_sum fun c _ => h i x b c
    _ = _ := by rw [← sum_mul, hq, one_mul]

theorem PairBound.exponential [Nonempty α] {e : Finset (ι → α)} {γ : ℝ} {L : ℕ}
    (h : PairBound w q δ) (hw : ∀ x, 0 ≤ w x) (hZ : 0 < ∑ x, w x)
    (hq₀ : ∀ b, 0 ≤ q b) (hq : ∑ b, q b = 1) (hd : 0 < δ) (hd' : δ ≤ 1) (hg : 0 < γ)
    (hs : ∀ t x, (∑ y ∈ fiber e t x, ∏ i ∈ t, q (y i)) ≤ (2 : ℝ)^(-γ * t.card))
    (hL : 2 * bits (Fintype.card α) + bitRate δ γ ≤ (L : ℝ) * bitRate δ γ) :
    (∑ x ∈ e, w x) / (∑ x, w x) ≤
      (2 : ℝ)^(-(bitRate δ γ * Fintype.card ι / (2 : ℝ)^(L+1))) := by
  have h1 : ∑ x, w x / (∑ y, w y) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hZ.ne'
  have hb := random_reveal_bits (fun x => div_nonneg (hw x) hZ.le) h1
    hq₀ hq hd hd' hg ((h.scale hZ).conditional hq) hs hL
  simpa only [div_eq_mul_inv, ← sum_mul] using hb

end DependentOverlaps.Reveal
