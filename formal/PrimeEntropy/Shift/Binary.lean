import PrimeEntropy.Shift.Cyclic

/-!
# A binary comparison for low-entropy laws

The Jensen gap of binary entropy increases as the two inputs move apart.
If the first law has small enough entropy, it has a heavy atom. A
permutation moving that atom then has the asserted binary gain, without
a support restriction.
-/

noncomputable section

open Finset Real EntropySubgroups.Section

namespace PrimeEntropy.Shift

private lemma chord {l x r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlx : l ≤ x) (hxr : x ≤ r) :
    (r - x) * binEntropy l + (x - l) * binEntropy r ≤ (r - l) * binEntropy x := by
  rcases hlx.eq_or_lt with rfl | hlt
  · simp
  rcases hxr.eq_or_lt with rfl | hrt
  · simp
  have h := strictConcave_binEntropy.concaveOn.neg.secant_mono_aux1
    (Set.mem_Icc.mpr ⟨hl, by linarith⟩) (Set.mem_Icc.mpr ⟨by linarith, hr⟩) hlt hrt
  simp only [Pi.neg_apply] at h
  linarith

/-- The Jensen gap increases when the upper input moves up and the other
input stays fixed. Both new arguments are compared with the same chord. -/
private lemma widen {x y z a : ℝ} (hx : 0 ≤ x) (hz : z ≤ 1)
    (hxy : x ≤ y) (hyz : y ≤ z) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    binEntropy (a * y + (1 - a) * x) + a * (binEntropy z - binEntropy y) ≤
      binEntropy (a * z + (1 - a) * x) := by
  rcases hyz.eq_or_lt with rfl | hlt
  · simp
  let m := a * y + (1 - a) * x
  let n := a * z + (1 - a) * x
  have hm : 0 ≤ m :=
    add_nonneg (mul_nonneg ha (hx.trans hxy)) (mul_nonneg (sub_nonneg.mpr ha') hx)
  have hmy : m ≤ y := by unfold m; nlinarith
  have hmn : m ≤ n := add_le_add_left (mul_le_mul_of_nonneg_left hlt.le ha) _
  have hnz : n ≤ z := by unfold n; nlinarith
  have h1 := chord hm hz hmy hlt.le
  have h2 := chord hm hz hmn hnz
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hmy.trans_lt hlt))
  change (z - m) * (binEntropy m + a * (binEntropy z - binEntropy y)) ≤
    (z - m) * binEntropy n
  linear_combination a * h1 + h2

/-- Binary mixing with event probabilities `p ≥ 1-t ≥ t ≥ q` gains at least
as much entropy as mixing the reflected binary pair `(1-t,t)`. -/
theorem binary_comparison {p q t θ : ℝ} (hp : p ≤ 1) (hq : 0 ≤ q)
    (hpt : 1 - t ≤ p) (hqt : q ≤ t) (ht : t ≤ 1 / 2)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    binEntropy (t + (1 - 2 * t) * θ) - binEntropy t ≤
      binEntropy ((1 - θ) * p + θ * q) -
        ((1 - θ) * binEntropy p + θ * binEntropy q) := by
  have hL := widen (hq.trans hqt) hp (show t ≤ 1 - t by linarith) hpt
    (sub_nonneg.mpr h1) (show 1 - θ ≤ 1 by linarith)
  have hR := widen (sub_nonneg.mpr hp) (show 1 - q ≤ 1 by linarith)
    (show 1 - p ≤ 1 - t by linarith) (sub_le_sub_left hqt 1) h0 h1
  rw [show (1 - θ) * (1 - t) + (1 - (1 - θ)) * t =
      1 - (t + (1 - 2 * t) * θ) by ring,
    binEntropy_one_sub, binEntropy_one_sub, sub_sub_cancel] at hL
  rw [show θ * (1 - t) + (1 - θ) * (1 - p) = 1 - ((1 - θ) * p + θ * t) by ring,
    show θ * (1 - q) + (1 - θ) * (1 - p) = 1 - ((1 - θ) * p + θ * q) by ring] at hR
  simp only [binEntropy_one_sub] at hR
  linarith

variable {α : Type*} [Fintype α] {P Q : α → ℝ} {θ t : ℝ}

private lemma merge_cell (hP : IsLaw P) (s : Finset α) :
    negMulLog (∑ x ∈ s, P x) ≤ ∑ x ∈ s, negMulLog (P x) := by
  have h : (∑ i ∈ s, P i) * (-log (∑ i ∈ s, P i)) ≤ ∑ x ∈ s, negMulLog (P x) := by
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    simp only [negMulLog, neg_mul, ← mul_neg]
    rcases (hP.1 x).eq_or_lt with he | he
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log he
      (single_le_sum (fun y _ => hP.1 y) hx))) he.le
  simpa only [negMulLog, neg_mul, mul_neg] using h

/-- Entropy of an event is bounded by entropy of the full observation. -/
theorem binEntropy_mass_le (hP : IsLaw P) (s : Finset α) :
    binEntropy (∑ x ∈ s, P x) ≤ H P := by
  classical
  have hm := sum_add_sum_compl s P
  rw [hP.2] at hm
  have h := add_le_add (merge_cell hP s) (merge_cell hP sᶜ)
  rw [sum_add_sum_compl, eq_sub_of_add_eq' hm] at h
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, H_eq_sum_negMulLog]
  exact h

theorem atom_le_one (hP : IsLaw P) (x : α) : P x ≤ 1 := by
  classical
  simpa only [sum_singleton] using (mass_mem hP {x}).2

/-- The closed endpoint `t = 1/2` is allowed. -/
theorem mode_lower (hP : IsLaw P) {x : α} (hm : ∀ y, P y ≤ P x) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / 2) (he : H P ≤ binEntropy t) : 1 - t ≤ P x := by
  classical
  have hhalf : (2 : ℝ)⁻¹ ≤ P x := by
    have hlog : H P ≤ log 2 := he.trans binEntropy_le_log_two
    calc
      (2 : ℝ)⁻¹ = exp (-log 2) := by rw [exp_neg, exp_log (by norm_num)]
      _ ≤ exp (-H P) := exp_le_exp.mpr (neg_le_neg hlog)
      _ ≤ P x := exp_neg_H_le hP hm
  by_contra! hlt
  have hh := binEntropy_strictAntiOn
    (Set.mem_Icc.mpr ⟨hhalf, atom_le_one hP x⟩)
    (Set.mem_Icc.mpr ⟨by linarith only [ht'], by linarith only [ht]⟩) hlt
  rw [binEntropy_one_sub] at hh
  have hu := binEntropy_mass_le hP {x}
  rw [sum_singleton] at hu
  exact hh.not_ge (hu.trans he)

theorem exists_heavy_atom (hP : IsLaw P) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (he : H P ≤ binEntropy t) : ∃ x, 1 - t ≤ P x := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ P (nonempty_of_sum_ne_zero (hP.2 ▸ one_ne_zero))
  exact ⟨x, mode_lower hP (fun y => hx y (mem_univ y)) ht ht' he⟩

/-- It suffices to distinguish the two laws at one atom. -/
theorem binary_gain (hP : IsLaw P) (hQ : IsLaw Q) (he : H Q = H P)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (ht : t ≤ 1 / 2)
    {x : α} (hp : 1 - t ≤ P x) (hq : Q x ≤ t) :
    H P + binEntropy (t + (1 - 2 * t) * θ) - binEntropy t ≤ H (mix θ P Q) := by
  classical
  have h := binary_gain_le hP hQ h0 h1 {x}
  simp only [sum_singleton, he] at h
  linarith [binary_comparison (atom_le_one hP x) (hQ.1 x) hp hq ht h0 h1]

theorem perm_binary_gain (hP : IsLaw P) (e : Equiv.Perm α) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (ht : t ≤ 1 / 2) {x : α} (hp : 1 - t ≤ P x) (hx : e x ≠ x) :
    H P + binEntropy (t + (1 - 2 * t) * θ) - binEntropy t ≤ H (mix θ P (P ∘ e)) := by
  classical
  have h := (mass_mem hP {e x, x}).2
  rw [sum_pair hx] at h
  exact binary_gain hP (isLaw_perm hP e) (H_perm P e) h0 h1 ht hp
    (show P (e x) ≤ t by linarith)

/-- A nontrivial cycle moves every atom. No missing-atom assumption is needed
for this low-entropy estimate. -/
theorem shiftOne_binary_gain {n : ℕ} [NeZero n] [Nontrivial (ZMod n)]
    {T : ZMod n → ℝ} (hT : IsLaw T) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (he : H T ≤ binEntropy t) :
    H T + binEntropy (t + (1 - 2 * t) * θ) - binEntropy t ≤ H (mix θ T (shiftOne T)) := by
  obtain ⟨x, hx⟩ := exists_heavy_atom hT ht ht' he
  refine perm_binary_gain hT (Equiv.subRight 1) h0 h1 ht' hx ?_
  change x - 1 ≠ x
  simp

end PrimeEntropy.Shift
