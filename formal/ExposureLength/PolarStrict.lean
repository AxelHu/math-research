import ExposureLength.FacePolar

/-! Strict linear inequalities vanishing on the original zero set
can be transferred from the polar to the cone simultaneously. -/

noncomputable section
namespace TangentChains.Depth

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {F : ι → E →ₗ[ℝ] ℝ} {x : E}

theorem average_negative [Fintype ι] {a : ι → ℝ} (ha : a ∈ stdSimplex ℝ ι)
    (hf : ∀ i, F i x < 0) : average F a x < 0 := by
  have hp : ∃ i, 0 < a i := by
    by_contra! hn
    have hu := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
    rw [ha.2] at hu
    exact one_pos.not_ge hu
  obtain ⟨i,hi⟩ := hp
  rw [average_eval]
  exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha.1 j) (hf j).le)
    ⟨i,Finset.mem_univ i,mul_neg_of_pos_of_neg hi (hf i)⟩

theorem average_vanish [Fintype ι] (a : ι → ℝ)
    (hf : ∀ p ∈ zeros K R, ∀ i, F i p = 0) (p : E) (hp : p ∈ zeros K R) :
    average F a p = 0 := by
  rw [average_eval]
  exact Finset.sum_eq_zero fun i _ => by rw [hf p hp i,mul_zero]

theorem strict_to_cone [Fintype ι] (hc : ConeHyp K) (hx : x ∈ polar K R)
    (hz : ∀ p ∈ zeros K R, ∀ i, F i p = 0) (hf : ∀ i, F i x < 0) :
    ∃ p ∈ K, ∀ i, F i p < 0 := by
  by_contra! hn
  obtain ⟨a,ha,he⟩ := multiplier hc F hn
  have hg : average F a ∈ DualFace K R := by
    intro p hp
    exact ⟨by rw [average_eval]; exact he _ hp,fun h0 => average_vanish a hz p ⟨hp,h0⟩⟩
  exact (average_negative ha hf).not_ge (hx _ hg)

theorem on_kernel [FiniteDimensional ℝ E] (hc : ConeHyp K) (q : E →ₗ[ℝ] ℝ) :
    ConeHyp (K ∩ {x | q x = 0}) := by
  constructor
  · exact ⟨hc.zero,map_zero q⟩
  · rintro p w ⟨hp,hp'⟩ ⟨hw,hw'⟩
    exact ⟨hc.add hp hw,by change q (p+w) = 0; rw [map_add,hp',hw',add_zero]⟩
  · rintro t p ht ⟨hp,hp'⟩
    exact ⟨hc.scale ht hp,by change q (t • p) = 0; rw [map_smul,hp',smul_zero]⟩
  · exact hc.closed.inter (isClosed_eq q.continuous_of_finiteDimensional continuous_const)
  exact fun _ hp hn => hc.pointed hp.1 hn.1

end TangentChains.Depth
