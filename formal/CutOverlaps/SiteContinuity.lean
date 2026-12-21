import CutOverlaps.GuardReports

/-! The entire independent experiment, including its unused
past, is uniformly absolutely continuous as the entrance
position and the cut locations vary. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps

variable {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {ρ : Measure X} {μ : Measure Y} {π : Measure Z}
    {ν : ι → Measure Y} {f : ι → X × Y → Z}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)]

theorem FamilyAC.mix (uniform : FamilyAC μ ν) (meas : ∀ i, Measurable (f i))
    (source : FamilyAC π (fun i => (ρ.prod μ).map (f i))) :
    FamilyAC π (fun i => (ρ.prod (ν i)).map (f i)) := by
  intro ε pos
  obtain ⟨D,large,bound⟩ := uniform.bound (half_pos pos)
  have live := zero_lt_one.trans_le large
  obtain ⟨δ,low,small⟩ := source _ (div_pos (half_pos pos) live)
  refine ⟨δ,low,?_⟩
  intro i E mE he
  have price := integrate_sections (ρ := ρ) (μ := μ) (ν := ν i) (meas i)
    mE MeasurableSet.univ live.le (half_pos pos).le (fun _ _ _ => trivial)
    (fun _ => bound i _ ((measurable_const.prodMk measurable_id) (meas i mE)))
  rw [probReal_univ,mul_one] at price
  have good := mul_le_mul_of_nonneg_left (small i E mE he) live.le
  rw [mul_div_cancel₀ _ live.ne'] at good
  exact price.trans ((add_le_add good le_rfl).trans_eq (add_halves _))

namespace Guarded
variable {A : Type*} [MeasurableSpace A] (p : Process A)
    {laws : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (laws i)]

theorem joint_ac (b : ι → ℤ) : FamilyAC p.law (fun i => joint p.law (b i)) := by
  intro ε hε
  obtain ⟨δ,hδ,low⟩ := (p.one_cut b).small hε
  exact ⟨δ,hδ,fun i E he small => (low i E he small).le⟩

theorem experiments (b : ι → ℕ) (uniform : FamilyAC (base p) laws) :
    FamilyAC p.law (fun i => experiment p (b i) (laws i)) := by
  have rightSide : FamilyAC p.law (fun i => right p (b i) (laws i)) := by
    refine uniform.mix (ρ := p.law) (f := fun i => attach (b i))
      (fun i => measurable_attach _) ?_
    have eq (i) : (p.law.prod (base p)).map (attach (b i)) = joint p.law (b i) :=
      right_base p (b i)
    simpa only [eq] using joint_ac p (fun i => (b i:ℤ))
  exact rightSide.mix (ρ := p.law) (f := fun _ => splice 0)
    (fun _ => measurable_splice _) (joint_ac p (fun _ => 0))

end Guarded
end CutOverlaps
