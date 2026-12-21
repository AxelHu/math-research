import ExposureLength.FloorPrivate

/-! A minimal weak cover of a nonnegative nonzero linear minorant
is independent. Subtract a signed relation from a scaled positive
representation until a coefficient vanishes. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {ι : Type*} [Fintype ι] {F : ι → E →ₗ[ℝ] ℝ}
    {a b : ι → ℝ} {s : Finset ι}

theorem essential.no_relation (h : essential K F g) (ha : a ∈ stdSimplex ℝ ι)
    (he : ∀ x ∈ K, g x ≤ average F a x) (hg : ∀ x ∈ K, 0 ≤ g x)
    (hp : ∃ x ∈ K, 0 < g x) (hb : average F b = 0) (hs : 0 ≤ ∑ j, b j) :
    ∀ i, b i = 0 := by
  have hpos := h.weights_pos ha he
  haveI : Nonempty ι := by
    by_contra! hh
    have hz : (∑ j, a j) = 0 := Finset.sum_of_isEmpty _
    exact zero_ne_one (hz.symm.trans ha.2)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => b j / a j) Finset.univ_nonempty
  let M := b i / a i
  let d (j) := M * a j - b j
  have hd (j) : 0 ≤ d j := sub_nonneg.mpr
    ((div_le_iff₀ (hpos j)).mp (hi _ (Finset.mem_univ _)))
  have hz : d i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hpos i).ne')
  have hsum : ∑ j, d j = M - ∑ j, b j := by
    simp only [d,Finset.sum_sub_distrib,← Finset.mul_sum,ha.2,mul_one]
  have hM : 0 ≤ M := by
    have hsum' := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hd j)
    linarith only [hsum',hsum,hs]
  have hd' (x) : average F d x = M * average F a x := by
    have hz' : ∑ j, b j * F j x = 0 := by rw [← average_eval,hb,LinearMap.zero_apply]
    simp only [average_eval,d,sub_mul,Finset.sum_sub_distrib,hz',sub_zero,
      mul_assoc,Finset.mul_sum]
  have hh := h.forces hd hz (fun x hx => by
    rw [hd',hsum]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hs) (hg x hx)).trans
      (mul_le_mul_of_nonneg_left (he x hx) hM))
  obtain ⟨x,hx,hx'⟩ := hp
  have h0 : M * average F a x = 0 := by
    rw [← hd',average_eval]
    exact Finset.sum_eq_zero fun j _ => by rw [hh,zero_mul]
  have hM' := (mul_eq_zero.mp h0).resolve_right (hx'.trans_le (he x hx)).ne'
  intro j
  have hj := sub_eq_zero.mp (hh j)
  exact hj.symm.trans (by rw [hM',zero_mul])

theorem essential.independent (h : essential K F g) (ha : a ∈ stdSimplex ℝ ι)
    (he : ∀ x ∈ K, g x ≤ average F a x) (hg : ∀ x ∈ K, 0 ≤ g x)
    (hp : ∃ x ∈ K, 0 < g x) : LinearIndependent ℝ F := by
  rw [Fintype.linearIndependent_iff]
  intro b hb
  rcases le_total 0 (∑ j, b j) with hs|hs
  · exact h.no_relation ha he hg hp hb hs
  have he' : average F (fun j => -b j) = 0 := by
    simp only [average,neg_smul,Finset.sum_neg_distrib,hb,neg_zero]
  have hs' : 0 ≤ ∑ j, -b j := by rw [Finset.sum_neg_distrib];exact neg_nonneg.mpr hs
  exact fun j => neg_eq_zero.mp (h.no_relation ha he hg hp he' hs' j)

end TangentChains.Minorants
