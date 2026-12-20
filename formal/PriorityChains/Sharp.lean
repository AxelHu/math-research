import PriorityChains.Disjoint

/-! Geometric scales force the optimal coefficient of the triangular penalty. -/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

def penalty (u : ℝ) := (1-u)^2 / (1+u)

def triangular {n : ℕ} (z : Fin (n+1) → ℝ) :=
  ∑ i : Fin n, penalty (z i.succ / z i.castSucc)

theorem triangular_geo (n : ℕ) {u : ℝ} (hu : 0 < u) :
    triangular (n := n) (fun i => u^i.val) = (n:ℝ)*penalty u := by
  have he (i : Fin n) : u^i.succ.val / u^i.castSucc.val = u := by
    rw [Fin.val_succ,Fin.val_castSucc,pow_succ]
    field_simp
  simp only [triangular,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem penalty_optimal {A B : ℝ} (h : ∀ u : ℝ, 0 < u → u ≤ 1 → A*penalty u ≤ B) :
    A ≤ B := by
  have hb : 0 ≤ B := by simpa [penalty] using h 1 zero_lt_one le_rfl
  by_contra! ha
  have hap := hb.trans_lt ha
  let u := (A-B)/(6*A)
  have hu : 0 < u := div_pos (sub_pos.mpr ha) (by positivity)
  have hl : u ≤ 1 := by
    unfold u
    rw [div_le_iff₀ (by positivity : 0 < 6*A)]
    linarith
  have hs : 6*A*u = A-B := by
    unfold u
    field_simp
  have ht := h u hu hl
  rw [penalty,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+u)] at ht
  linarith only [ht,hs,mul_lt_mul_of_pos_right ha hu,mul_nonneg hap.le (sq_nonneg u),
    mul_pos hap hu]

/-- A bound uniform in the original probability model must respect this coefficient.
Here n counts gaps, so the number of labels is n+1. -/
theorem triangular_sharp {n : ℕ} (hn : 0 < n) {c G : ℝ}
    (h : ∀ z : Fin (n+1) → ℝ, (∀ i, 0 < z i) → Antitone z →
      ∀ (μ : Measure (Fin (n+1))), IsProbabilityMeasure μ →
      ∀ T : Fin (n+1) → Set (Fin (n+1)), (∀ i, MeasurableSet (T i)) →
      0 < sSup (costs μ 2 (fun i => (z i)^4) T) →
      (numeratorRoot μ T (fun i => (z i)^4))^2 / sSup (costs μ 2 (fun i => (z i)^4) T) +
        c*triangular z ≤ G) :
    c ≤ (G-((n:ℝ)+1))/n := by
  rw [le_div_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))]
  apply penalty_optimal
  intro u hu hl
  let z := fun i : Fin (n+1) => u^i.val
  have hz (i) : 0 < z i := pow_pos hu _
  have hanti : Antitone z := fun _ _ hij => pow_le_pow_of_le_one hu.le hl hij
  obtain ⟨μ,hp,hd,he⟩ := baseline (h := fun i => (z i)^4) (fun i => pow_pos (hz i) _)
  have hh := h z hz hanti μ hp (fun i => {i}) (fun i => measurableSet_singleton i) hd
  rw [he,Fintype.card_fin,Nat.cast_add,Nat.cast_one,triangular_geo n hu] at hh
  linarith only [hh]

end PriorityChains
