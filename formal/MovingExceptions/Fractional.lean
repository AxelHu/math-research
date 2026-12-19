import MovingExceptions.TubeCost
import MovingExceptions.History

/-! No single separation threshold is needed. It suffices to control
a fractional moment of the number of bins, separately at each subspace. -/
noncomputable section
namespace MovingExceptions.Strips
open MeasureTheory Module Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {d : ℕ} {a B r s δ β L : ℝ} {S : ι → Set E}

theorem cost_sum (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1)
    (hs : 0 < s) (hβ : 0 ≤ β) (hL : 1 ≤ L)
    (hstep : ∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      ∃ y : ι → ℝ, (∀ i, StepBound (S i) J B r (d*s) s δ β (y i)) ∧
        ∑ i, w i * y i ≤ L) :
    ∃ F : (Fin d → ι) → ℝ, (∀ u, PartialCover (⋂ j, S (u j)) d s δ β (F u)) ∧
      ∑ u, (∏ j, w (u j)) * F u ≤ L^d := by
  apply history_bound w hw (fun n u => PartialCover (⋂ j, S (u j)) n s δ β)
    (fun _ => initial _ _ _ _) (zero_le_one.trans hL)
  intro n hn u z h
  obtain ⟨hz,h⟩ := h
  rcases h with hd | ⟨R,V,q,hq,h,hV,hcost⟩
  · refine ⟨fun _ => z,fun _ => ⟨hz,Or.inl hd⟩,?_⟩
    rw [← sum_mul,mul_comm z L]
    exact mul_le_mul_of_nonneg_right (hsum.trans hL) (zero_le_one.trans hz)
  obtain ⟨y,hy,hy'⟩ := hstep n hn _ (h.dim hq)
  refine ⟨fun i => z * y i,fun i => ?_,?_⟩
  · have heq : (⋂ j, S ((Fin.snoc u i : Fin (n+1) → ι) j)) =
        (⋂ j, S (u j)) ∩ S i := by
      ext x
      simp only [Set.mem_iInter,Set.mem_inter_iff]
      constructor
      · intro hx
        exact ⟨fun j => by simpa using hx j.castSucc,by simpa using hx (Fin.last n)⟩
      · rintro ⟨ha,hb⟩ j
        induction j using Fin.lastCases with
        | cast k => simpa using ha k
        | last => simpa using hb
    rw [heq]
    exact update hz hq h hV hcost hs
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) hs.le) hβ (hy i)
  · simp_rw [mul_left_comm (w _) z,← mul_sum]
    exact mul_le_mul_of_nonneg_left hy' (zero_le_one.trans hz)

variable [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

theorem fractional_integral (hμ : μ.real Set.univ ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1)
    (hS : ∀ i, MeasurableSet (S i))
    (hs : 0 < s) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hL : 1 ≤ L)
    (hflat : Flat μ d (d*s) δ)
    (hstep : ∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      ∃ y : ι → ℝ, (∀ i, StepBound (S i) J B r (d*s) s δ β (y i)) ∧
        ∑ i, w i * y i ≤ L) :
    (∫ x, (∑ i, (S i).indicator (fun _ => w i) x)^d ∂μ) ≤ δ^β * L^d := by
  obtain ⟨F,hF,hb⟩ := cost_sum w hw hsum hs hβ hL hstep
  have h := incidence_integral (μ:=μ) (fun u : Fin d → ι => ∏ j, w (u j))
    (fun u => ⋂ j, S (u j)) (fun u => MeasurableSet.iInter fun j => hS (u j))
  simp_rw [incidence_power w S d]
  rw [h.2]
  calc
    _ ≤ ∑ u : Fin d → ι, (∏ j, w (u j)) * (δ^β * F u) := by
      exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (finish hμ hflat hδ hβ hβ' (hF u))
        (prod_nonneg fun j _ => hw (u j))
    _ ≤ _ := by
      simp_rw [mul_left_comm (∏ j, w _) (δ^β),← mul_sum]
      exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hδ _)

theorem fractional (hd : 0 < d) (hμ : μ.real Set.univ ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1)
    (hS : ∀ i, MeasurableSet (S i)) (ha : 0 ≤ a) (thick : ∀ i, a ≤ μ.real (S i))
    (hs : 0 < s) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hL : 1 ≤ L)
    (hflat : Flat μ d (d*s) δ)
    (hstep : ∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      ∃ y : ι → ℝ, (∀ i, StepBound (S i) J B r (d*s) s δ β (y i)) ∧
        ∑ i, w i * y i ≤ L) :
    (a * ∑ i, w i)^d ≤ δ^β * L^d := by
  obtain ⟨F,hF,hb⟩ := cost_sum w hw hsum hs hβ hL hstep
  rw [← zero_add (δ^β * L^d)]
  apply incidence_moment hμ hd w hw hsum S hS ha le_rfl thick (fun u => δ^β * F u)
  · intro u
    rw [zero_add]
    exact finish hμ hflat hδ hβ hβ' (hF u)
  · simp_rw [mul_left_comm (∏ j, w _) (δ^β),← mul_sum]
    exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hδ _)

end MovingExceptions.Strips
