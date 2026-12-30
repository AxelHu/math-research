module

public import PriceWeyr.Expansion

/-!
# A summable upper bound on all finite-order errors of one price

We index the observations from zero: index h means that h+1 copies are
available. A coordinate of length l is visible once 2l+1 copies are
available. Up to that point its contribution is at most |a|/l.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

open Filter Topology

variable {ι : Type*} {a : ι → ℝ} {level : ι → ℕ}

/-- Entry of the error estimate, with copies counted from index zero. -/
def term (level : ι → ℕ) (a : ι → ℝ) (i : ι) (h : ℕ) :=
  if h < 2 * level i then |a i| / (level i : ℝ) else 0

theorem term_nonneg (level : ι → ℕ) (a : ι → ℝ) (i : ι) (h : ℕ) :
    0 ≤ term level a i h := by
  unfold term
  split
  · exact div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Uniform in the choice of a pair at each observation order. -/
def envelope (level : ι → ℕ) (a : ι → ℝ) (h : ℕ) : ℝ := ∑' i, term level a i h

theorem envelope_nonneg (level : ι → ℕ) (a : ι → ℝ) (h : ℕ) :
    0 ≤ envelope level a h := tsum_nonneg fun i => term_nonneg level a i h

private theorem term_support (level : ι → ℕ) (a : ι → ℝ) (i : ι) :
    ∀ h ∉ Finset.range (2 * level i), term level a i h = 0 := by
  intro h hh
  exact ite_eq_right (fun hlt => hh (Finset.mem_range.mpr hlt))

theorem term_total (hl : ∀ i, 0 < level i) (a : ι → ℝ) (i : ι) :
    ∑' h, term level a i h = 2 * |a i| := by
  rw [tsum_eq_sum (term_support level a i)]
  rw [Finset.sum_congr (s₂ := Finset.range (2 * level i))
    (f := term level a i) (g := fun _ => |a i| / (level i : ℝ)) rfl
    (fun _ hm => ite_eq_left (Finset.mem_range.mp hm)), Finset.sum_const, Finset.card_range]
  have hi : (0 : ℝ) < level i := by exact_mod_cast hl i
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_cancel₀ _ hi.ne']

private theorem summable_terms (hl : ∀ i, 0 < level i)
    (ha : Summable fun i => |a i|) : Summable (Function.uncurry (term level a)) := by
  apply (summable_prod_of_nonneg (fun x => term_nonneg level a x.1 x.2)).mpr
  refine ⟨fun i => summable_of_ne_finset_zero (term_support level a i), ?_⟩
  change Summable (fun i => ∑' h, term level a i h)
  simp only [term_total hl]
  exact ha.mul_left 2

theorem term_summable (hl : ∀ i, 0 < level i) (ha : Summable fun i => |a i|) (h : ℕ) :
    Summable (fun i => term level a i h) :=
  (summable_terms hl ha).prod_symm.prod_factor h

theorem envelope_summable (hl : ∀ i, 0 < level i) (ha : Summable fun i => |a i|) :
    Summable (envelope level a) := (summable_terms hl ha).prod_symm.prod

/-- Counting each coordinate exactly twice its length. -/
theorem envelope_total (hl : ∀ i, 0 < level i) (ha : Summable fun i => |a i|) :
    ∑' h, envelope level a h = 2 * ∑' i, |a i| := by
  unfold envelope
  rw [Summable.tsum_comm (summable_terms hl ha)]
  simp only [term_total hl, tsum_mul_left]

theorem envelope_antitone (hl : ∀ i, 0 < level i) (ha : Summable fun i => |a i|) :
    Antitone (envelope level a) := by
  intro h k hhk
  have hs := (summable_terms hl ha).prod_symm
  refine Summable.tsum_le_tsum ?_ (hs.prod_factor k) (hs.prod_factor h)
  intro i
  change term level a i k ≤ term level a i h
  by_cases hk : k < 2 * level i
  · simp [term, hk, lt_of_le_of_lt hhk hk]
  · rw [term, ite_eq_right hk]
    exact term_nonneg level a i h

/-- A summable monotone nonnegative sequence is little-o of 1/(h+1). -/
theorem decay {u : ℕ → ℝ} (hu : Summable u) (hpos : ∀ h, 0 ≤ u h) (hmono : Antitone u) :
    Tendsto (fun h : ℕ => ((h : ℝ) + 1) * u h) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun h : ℕ => h / 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (2*n)] with h hh
    omega
  have ht := ((tendsto_sum_nat_add u).comp hhalf).const_mul (2 : ℝ)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro h
    exact mul_nonneg (by positivity) (hpos h)
  intro h
  let n := h / 2
  have htail : ((n : ℝ) + 1) * u h ≤ ∑' k, u (k + n) := by
    have hs := (summable_nat_add_iff n).mpr hu
    refine le_trans ?_ (hs.sum_le_tsum (Finset.range (n+1)) (fun k _ => hpos _))
    have hi : ∑ _k ∈ Finset.range (n+1), u h ≤ ∑ k ∈ Finset.range (n+1), u (k+n) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn := Finset.mem_range.mp hk
      exact hmono (by unfold n at *; omega)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] using hi
  have hle : (h : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    exact_mod_cast (show h + 1 ≤ 2 * (n + 1) by unfold n; omega)
  refine (mul_le_mul_of_nonneg_right hle (hpos h)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left htail (by norm_num)

end PhasePrices.Weyr
