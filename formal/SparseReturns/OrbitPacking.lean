import SparseReturns.ShortOrbit
import SparseReturns.Probability

/-!
# A single letter at the denominator resolution

Translation beyond the observed square is only used for counting.
All information is read on the original square itself.
-/

open Real Finset TwoStrips FibreEntropy MeasureTheory

namespace SparseReturns
noncomputable section

variable {m M L : ℕ} {x y T : ℝ}

theorem direct_decode (hm : 0 < m) (hL : 0 < L)
    (hy : IntegralReal (m*y))
    (ht : m * (2*(6^(2*M)*|x-y|)+1/L) < 1)
    {u u' : Square M} (he : letters M L x u = letters M L x u') :
    value y u = value y u' := by
  have hs (a : Square M) :
      |scale a*x - scale a*y| ≤ 6^(2*M)*|x-y| := by
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hb : scale a ≤ (6:ℕ)^(2*M) := by
      change 2^a.1.val * 3^a.2.val ≤ (2*3:ℕ)^(2*M)
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast hb
  apply unique_grid hm (scale_division hy (scale u)) (scale_division hy (scale u'))
    (⌊scale u*x⌋-⌊scale u'*x⌋)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pair_error hL (hs u) (hs u') he)
    (Nat.cast_nonneg _)) ht

theorem orbit_rich (hm : 0 < m) (hc : m.Coprime 6) (hL : 0 < L)
    (hy : IntegralReal (m*y))
    (ht : m * (2*(6^(2*M)*|x-y|)+1/L) < 1)
    (hcard : 4 * exp T ≤ (orbit y M).card) :
    Rich (letters M L x) ((M:ℝ)^2 * T) := by
  let V := ↥(orbit y M)
  have hV : (Fintype.card V : ℝ) = (orbit y M).card := by
    simp [V]
  have hpos : 0 < (Fintype.card V : ℝ) := by
    rw [hV]
    exact lt_of_lt_of_le (by positivity) hcard
  letI : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
  have hr (z : V) : ∃ u : Square M, value y u = z.1 := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp z.property
    exact ⟨u,hu⟩
  choose v hv using hr
  have hi : Function.Injective (fun z => value y (v z)) := by
    intro a b he
    exact Subtype.ext ((hv a).symm.trans (he.trans (hv b)))
  intro w hw hs hposw
  let c := fun u (_ : Unit) => letters M L x u
  have hp := pack_translates (c := c) hc hy hi
    (fun _ _ he => direct_decode hm hL hy ht (congrFun he ()))
  have hb : exp T * Fintype.card (Square (2*M)) ≤
      (Fintype.card (Square M) : ℝ) * Fintype.card V := by
    rw [hV]
    simp only [Square, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left hcard (sq_nonneg (M:ℝ))]
  have h := packed_information (c := c) (p := fun u r => shift u (v r)) hw hs hp (fun u _ => hposw u) (exp_pos T) hb
  simpa [Square, c, sq] using h

theorem orbit_window {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hM : 0 < M) (hL : 0 < L)
    {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, ∃ (m : ℕ) (y : ℝ) (N : ℕ), 0 < m ∧ m.Coprime 6 ∧
      IntegralReal (m*y) ∧ m * (2*(6^(2*M)*|x-y|)+1/L) < 1 ∧
      4 * exp T ≤ (min M (orbit y N).card : ℕ)) :
    μ.real s * T ≤ gridEntropy μ L := by
  have hr (x : ℝ) (hx : x ∈ s) : Rich (letters M L x) ((M:ℝ)^2 * T) := by
    obtain ⟨d,z,N,hd,hc,hz,ht,hb⟩ := h x hx
    exact orbit_rich hd hc hL hz ht
      (hb.trans (Nat.cast_le.mpr (orbit_growth z M N)))
  have ht := rich_event (cell_obs L)
    (b := fun t : Square M => fun x => letters M L x t)
    (fun t => scaled_obs L (scale t)) (square_mass h₂ h₃) hs hr
  simp only [Square, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ)^2 by positivity)
  unfold gridEntropy
  nlinarith

end
end SparseReturns
