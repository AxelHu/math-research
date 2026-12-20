import LatticeStationarity.Finite

/-! The sharp factor from all contracting finite places. The finite
places in the product formula already include local degrees. -/

noncomputable section

namespace LatticeStationarity

open NumberField Finset

variable {K : Type*} [Field K] [NumberField K] {β z : K} {n g : ℕ} {S : Finset K}

def finiteFactor (β : K) : ℝ := ∏ᶠ v : FinitePlace K, min (v β) 1

theorem finite_support (hb : β ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => min (v β) 1) :=
  (FinitePlace.hasFiniteMulSupport hb).min Function.hasFiniteMulSupport_one

theorem finite_pos (hb : β ≠ 0) : 0 < finiteFactor β := by
  classical
  let t := (finite_support hb).toFinset
  have h : Function.mulSupport (fun v : FinitePlace K => min (v β) 1) ⊆ ↑t :=
    fun _ hx => (Set.Finite.mem_toFinset _).mpr hx
  rw [finiteFactor, finprod_eq_prod_of_mulSupport_subset _ h]
  exact prod_pos (fun v _ => lt_min (FinitePlace.pos_iff.mpr hb) zero_lt_one)

theorem finite_le_one (hb : β ≠ 0) : finiteFactor β ≤ 1 := by
  simpa only [finiteFactor,finprod_one] using finprod_le_finprod
    (finite_support hb) (fun v => le_min (v.1.nonneg _) zero_le_one)
    Function.hasFiniteMulSupport_one (fun v => min_le_right (v β) 1)

theorem Cancellation.finite_decay (h : Cancellation S β n g z) (hi : IntegralDigits S)
    (v : FinitePlace K) : v z ≤ (min (v β) 1) ^ g := by
  rcases le_total 1 (v β) with hv|hv
  · rw [min_eq_right hv, one_pow]
    exact h.integral hi v
  obtain ⟨m,a,ha,he⟩ := h.right
  have hn : v (-z) = v z := v.1.map_neg _
  rw [← hn, he, map_mul, map_pow, min_eq_left hv]
  exact mul_le_of_le_one_right (pow_nonneg (v.1.nonneg _) _)
    (finite_expansion v hv (fun i h => hi v _ (ha i h)))

theorem Cancellation.finite_sharp (h : Cancellation S β n g z) (hi : IntegralDigits S)
    (hb : β ≠ 0) (hz : z ≠ 0) :
    (∏ᶠ v : FinitePlace K, v z) ≤ finiteFactor β ^ g := by
  rw [finiteFactor, finprod_pow (finite_support hb)]
  exact finprod_le_finprod (FinitePlace.hasFiniteMulSupport hz) (fun v => v.1.nonneg _)
    ((finite_support hb).pow g) (h.finite_decay hi)

end LatticeStationarity
