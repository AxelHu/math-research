import CutOverlaps.PairOpenStatement

/-! A real homothety coordinate is automatically bounded under
relative compactness of one letter image. Its signed ratios are
the actual multipliers of the generators. -/

noncomputable section
open Set Filter Topology Function Metric
namespace RealMultipliers

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}

structure RealModel (Ω : Set ℂ) (φ : ι → ℂ → ℂ) where
  h : ℂ → ℂ
  k : ℂ → ℂ
  U : Set ℂ
  chart : Chart Ω U h k
  bounded : Bornology.IsBounded U
  p : ι → ℂ
  inside : ∀ i, p i ∈ Ω
  fixed : ∀ i, φ i (p i) = p i
  a : ι → ℝ
  size : ∀ i, 0 < |a i| ∧ |a i| < 1
  action : ∀ i, ∀ z ∈ Ω, h (φ i z) = h (p i) + (a i : ℂ) * (h z - h (p i))

namespace OpenFamily

variable (F : OpenFamily Ω φ)
include F

theorem homothety_model (hom : ConjugateHomothetic Ω (range φ)) :
    Nonempty (RealModel Ω φ) := by
  obtain ⟨h,hol,inj,hom⟩ := hom
  choose a nz b eq using fun i => hom _ (mem_range_self i)
  have each (i) : ∃ x ∈ Ω, φ i x = x := (F.fixed_point [i] (List.cons_ne_nil _ _)).1.exists
  choose p inside fixed using each
  have C := chart F.op hol inj
  have size (i) : 0 < |a i| ∧ |a i| < 1 := by
    have d := (hol _ (inside i)).differentiableAt.hasDerivAt
    have d₁ := d.comp_of_eq (p i) ((F.letter i).hol _ (inside i)).differentiableAt.hasDerivAt
      (fixed i).symm
    have d₂ := ((d.const_mul (a i : ℂ)).add_const (b i)).congr_of_eventuallyEq
      (show h ∘ φ i =ᶠ[𝓝 (p i)] fun z => (a i : ℂ) * h z + b i from
        (F.op.eventually_mem (inside i)).mono fun z hz => eq i z hz)
    have same := d₁.unique d₂
    rw [mul_comm] at same
    have slope : deriv (φ i) (p i) = (a i : ℂ) := mul_right_cancel₀ (C.nonzero (inside i)) same
    have bounds : 0 < ‖deriv (φ i) (p i)‖ ∧ ‖deriv (φ i) (p i)‖ < 1 :=
      (F.fixed_point [i] (List.cons_ne_nil _ _)).2 _ (inside i) (fixed i)
    rwa [slope,Complex.norm_real,Real.norm_eq_abs] at bounds
  have bound : Bornology.IsBounded (h '' Ω) := by
    obtain ⟨x,hx⟩ := F.conn.nonempty
    obtain ⟨i,_⟩ := F.moves x hx
    have compact := (F.compact i).image_of_continuousOn
      (hol.continuousOn.mono (F.letter i).inner)
    let T := fun z => (z - b i) / (a i : ℂ)
    refine (compact.image (show Continuous T by unfold T; fun_prop)).isBounded.subset ?_
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨h (φ i z),mem_image_of_mem _ (subset_closure (mem_image_of_mem _ hz)),?_⟩
    unfold T
    rw [eq i z hz,add_sub_cancel_right,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (nz i))]
  refine ⟨⟨_,_,_,C,bound,p,inside,fixed,a,size,?_⟩⟩
  intro i z hz
  have center := eq i _ (inside i)
  rw [fixed] at center
  rw [eq i z hz]
  linear_combination -center

end OpenFamily

namespace RealModel

variable (r : RealModel Ω φ)

def centres (i : ι) := r.h (r.p i)

include r in
theorem homothetic : ConjugateHomothetic Ω (range φ) := by
  refine ⟨r.h,r.chart.hol,r.chart.left.injOn,?_⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨r.a i,abs_pos.mp (r.size i).1,r.h (r.p i)-(r.a i:ℂ)*r.h (r.p i),?_⟩
  intro z hz
  rw [r.action _ _ hz]
  ring

end RealModel
end RealMultipliers
