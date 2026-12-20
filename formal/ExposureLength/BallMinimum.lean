import ExposureLength.FacePolar

/-! Minimize the finite maximum on a closed ball in the polar.
The strict negative value is obtained by a short positive step. -/

noncomputable section
namespace TangentChains.Depth

open Metric
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {K : Set E} {R : E → ℝ} {x : E} {r : ℝ} {G : ι → E →ₗ[ℝ] ℝ}

omit [Fintype ι] in
theorem short_step (hr : 0 < r) (hx : x ∈ polar K R) (h0 : ∀ i, G i x ≤ 0)
    (hd : ∃ z ∈ K, ∀ i, G i z < 0) :
    ∃ y ∈ polar K R, y ∈ closedBall x r ∧ ∀ i, G i y < 0 := by
  obtain ⟨z,hz,hn⟩ := hd
  let t := r / (‖z‖+1)
  have ht : 0 < t := div_pos hr (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
  have hb : t * ‖z‖ ≤ r := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < ‖z‖+1)]
    linarith only [hr]
  refine ⟨x+t • z,polar_add hx (polar_scale ht.le (polar_mem hz)),?_,?_⟩
  · simpa [mem_closedBall,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos ht] using hb
  intro i
  rw [map_add,map_smul,smul_eq_mul]
  exact add_neg_of_nonpos_of_neg (h0 i) (mul_neg_of_pos_of_neg ht (hn i))

theorem ball_minimum [Nonempty ι] [FiniteDimensional ℝ E] (hr : 0 < r)
    (hx : x ∈ polar K R) (h0 : ∀ i, G i x ≤ 0) (hd : ∃ z ∈ K, ∀ i, G i z < 0) :
    ∃ y ∈ polar K R, y ∈ closedBall x r ∧ ∃ c : ℝ, c < 0 ∧
      (∀ i, G i y ≤ c) ∧ ∀ p ∈ polar K R, p ∈ closedBall x r → ∃ i, c ≤ G i p := by
  let A := polar K R ∩ closedBall x r
  have ha : IsCompact A := (isCompact_closedBall x r).inter_left (polar_closed K R)
  let M (p : E) := Finset.univ.sup' Finset.univ_nonempty (fun i => G i p)
  have hm : Continuous M := Continuous.finset_sup'_apply (f := fun i p => G i p)
    Finset.univ_nonempty fun i _ => (G i).continuous_of_finiteDimensional
  obtain ⟨z,hz,hb,hn⟩ := short_step hr hx h0 hd
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := ha.exists_isMinOn ⟨z,hz,hb⟩ hm.continuousOn
  have hz' : M z < 0 := (Finset.sup'_lt_iff _).mpr fun i _ => hn i
  refine ⟨y,hy,hy',M y,(he ⟨hz,hb⟩).trans_lt hz',?_,?_⟩
  · exact fun i => Finset.le_sup' (fun i => G i y) (Finset.mem_univ i)
  intro p hp hb'
  have ht : M y ≤ M p := he ⟨hp,hb'⟩
  obtain ⟨i,_,hi⟩ := (Finset.le_sup'_iff _).mp ht
  exact ⟨i,hi⟩

end TangentChains.Depth
