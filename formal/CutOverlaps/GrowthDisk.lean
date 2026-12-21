import CutOverlaps.GrowthLetters

/-! An inner disk is automatic from a single nonsingular
letter. Its geometry fixes a common exponential constant
for the polynomial estimate on the outer compact set. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Growth
open Components

variable {A : Type*} [Nonempty A] {g : A → ℂ → ℂ} {I J : Set ℂ}

theorem disk (r : RegularSystem g I J) (live : I.Nonempty) :
    ∃ (c : ℂ) (R : ℝ) (k : ℕ), 0 < R ∧ ball c R ⊆ I ∧
      ∀ z ∈ J, 1+2*dist z c/R ≤ (2:ℝ)^k := by
  obtain ⟨x,hx⟩ := live
  let a := Classical.arbitrary A
  obtain ⟨d,nz,der⟩ := r.regular a x (r.sub hx)
  have image : g a '' J ∈ 𝓝 (g a x) := by
    rw [←der.map_nhds_eq nz]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp (r.inside hx))
  obtain ⟨R,pos,inside⟩ := Metric.mem_nhds_iff.mp image
  obtain ⟨k,high⟩ := pow_unbounded_of_one_lt (1+2*diam J/R) (by norm_num : (1:ℝ) < 2)
  refine ⟨g a x,R,k,pos,inside.trans (r.forward a).image_subset,?_⟩
  intro z hz
  have close := dist_le_diam_of_mem r.compact.isBounded hz
    (r.sub (r.forward a (r.sub hx)))
  refine le_trans ?_ high.le
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left close (by norm_num : (0:ℝ) ≤ 2)) pos.le)

end CutOverlaps.Growth
