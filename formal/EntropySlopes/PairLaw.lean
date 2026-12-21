import EntropySlopes.Endpoint
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product measure and additive energy

The quantized sum of two independent observations has the finite
convolution as its law. The mass of any one displacement of a finite
law against itself is bounded by the mass of the zero displacement.
-/

open Finset MeasureTheory

noncomputable section

namespace EntropySlopes

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [DecidableEq G]
variable (μ : Measure Ω) [IsFiniteMeasure μ] {U : Finset G} {f : Ω → G}

theorem sum_law (hf : ∀ x, f x ∈ U) (hm : ∀ z, MeasurableSet {x | f x = z}) (t : G) :
    (μ.prod μ).real {p : Ω × Ω | f p.1 + f p.2 = t} =
      conv U (fun z => μ.real {x | f x = z}) (fun z => μ.real {x | f x = z}) t := by
  let S := (U ×ˢ U).filter (fun z => z.1 + z.2 = t)
  let e (z : G × G) := {x | f x = z.1} ×ˢ {x | f x = z.2}
  have he : {p : Ω × Ω | f p.1 + f p.2 = t} = ⋃ z ∈ S, e z := by
    ext p
    rw [Set.mem_iUnion₂]
    constructor
    · intro hp
      exact ⟨(f p.1,f p.2),mem_filter.mpr
        ⟨mem_product.mpr ⟨hf _,hf _⟩,hp⟩,rfl,rfl⟩
    rintro ⟨⟨u,v⟩,hz,hu,hv⟩
    change f p.1 = u at hu
    change f p.2 = v at hv
    change f p.1 + f p.2 = t
    rw [hu,hv]
    exact (mem_filter.mp hz).2
  have hd : (↑S : Set (G × G)).PairwiseDisjoint e := by
    intro z _ w _ hne
    apply Set.disjoint_left.mpr
    rintro p ⟨hz,hz'⟩ ⟨hw,hw'⟩
    exact hne (Prod.ext ((show f p.1 = z.1 from hz).symm.trans hw)
      ((show f p.2 = z.2 from hz').symm.trans hw'))
  rw [he,measureReal_biUnion_finset hd (fun z _ => (hm z.1).prod (hm z.2))]
  exact sum_congr rfl fun _ _ => measureReal_prod_prod _ _

theorem translate_inner (U : Finset G) (p : G → ℝ) (z : G) :
    ∑ t ∈ U with z+t ∈ U, p (z+t)*p t ≤ ∑ t ∈ U, p t ^ 2 := by
  let S := U.filter fun t => z+t ∈ U
  have hi : S.image (fun t => z+t) ⊆ U := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp ht).2
  have h₁ : ∑ t ∈ S, p (z+t)^2 ≤ ∑ t ∈ U, p t ^ 2 := by
    rw [← sum_image (f := fun t => p t ^ 2) (add_right_injective z).injOn]
    exact sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)
  have h₂ : ∑ t ∈ S, p t^2 ≤ ∑ t ∈ U, p t ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hs : ∑ t ∈ S, p (z+t)*p t ≤ ∑ t ∈ S, (p (z+t)^2 + p t^2)/2 :=
    sum_le_sum (fun t _ => by linarith only [sq_nonneg (p (z+t)-p t)])
  rw [← sum_div,sum_add_distrib] at hs
  change ∑ t ∈ S, p (z+t)*p t ≤ _
  linarith only [hs,h₁,h₂]

theorem displacement_le (hf : ∀ x, f x ∈ U) (z : G) :
    (μ.prod μ).real {p : Ω × Ω | f p.1 - f p.2 = z} ≤
    ∑ u ∈ U, μ.real {x | f x = u} ^ 2 := by
  let S := U.filter fun t => z+t ∈ U
  let e (t : G) := {x | f x = z+t} ×ˢ {x | f x = t}
  have he : {p : Ω × Ω | f p.1 - f p.2 = z} ⊆ ⋃ t ∈ S, e t := by
    intro p hp
    have h := sub_eq_iff_eq_add.mp (show f p.1 - f p.2 = z from hp)
    exact Set.mem_iUnion₂.mpr ⟨f p.2,mem_filter.mpr ⟨hf _,h ▸ hf p.1⟩,h,rfl⟩
  apply (measureReal_mono he (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le S e).trans
  apply le_trans _ (translate_inner U (fun u => μ.real {x | f x = u}) z)
  exact le_of_eq (sum_congr rfl fun _ _ => measureReal_prod_prod _ _)

end EntropySlopes
