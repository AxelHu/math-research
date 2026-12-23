import CutOverlaps.PacketGainListCalibrate
import CutOverlaps.DerivativeGrid
import CutOverlaps.ReadableFlag

/-! Count derivative cells by covering each possible input
interval separately. The level of a gate can be part of the
interval tag. The count does not condition on that level. -/

noncomputable section
open Set MeasureTheory CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components

variable {Ω Γ Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Y]
    {μ : Measure Ω} {γ : Measure Γ}
    {ν : Measure Y} {β δ ρ : ℝ}
    {P V O H F : Cells Ω} {R : Set Ω} {code : Ω → I} {x : I → ℝ}
open Phase
open scoped Classical

variable [Fintype Γ] [MeasurableSingletonClass Γ] {Z : Type*} {N M : ℕ}

def scalar (N : ℕ) (f : Γ → ℝ) := grid N (fun g (_ : Unit) => f g)

theorem cover (f : Γ → ℝ) (Q : Set Γ) (hits : Γ → Z → Prop) (tags : Finset Z)
    (all : ∀ g ∈ Q, ∃ a ∈ tags, hits g a)
    (near : ∀ g ∈ Q, ∀ h ∈ Q, ∀ a, hits g a → hits h a → |f g-f h| ≤ M*period N) :
    ∃ L : Finset (Set Γ), L.card ≤ tags.card * (2*M+1) ∧
      ∀ g ∈ Q, (scalar N f).atPoint g ∈ L := by
  have per (a : Z) : ∃ U : Finset (Set Γ), U.card ≤ 2*M+1 ∧
      ∀ g ∈ Q, hits g a → (scalar N f).atPoint g ∈ U := by
    by_cases exists' : ∃ h ∈ Q, hits h a
    · obtain ⟨h,hq,hh⟩ := exists'
      obtain ⟨U,bound,incl⟩ := tile_cover (fun g (_ : Unit) => f g) (fun _ => f h) N M
      refine ⟨U,by simpa [boxes] using bound,?_⟩
      exact fun g hq' hg => incl g (fun _ => near g hq' h hq a hg hh)
    exact ⟨∅,Nat.zero_le _,fun g q hit => (exists' ⟨g,q,hit⟩).elim⟩
  choose U bound incl using per
  refine ⟨tags.biUnion U,?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (fun a _ => bound a)).trans_eq (by simp))
  intro g hg
  obtain ⟨a,tag,hit⟩ := all g hg
  exact Finset.mem_biUnion.mpr ⟨a,tag,incl a g hg hit⟩

theorem scalar_card (f : Γ → ℝ) (bound : ∀ g, |f g| ≤ M*period N) :
    (scalar N f).parts.card ≤ 2*M+1 := by
  have a := grid_size (L := N) (C := M) (f := fun g (_ : Unit) => f g) (fun g _ => bound g)
  simpa only [boxes,Fintype.card_unit,pow_one] using a

theorem scalar_meas (N : ℕ) (f : Y → Γ → ℝ) (meas : ∀ g, Measurable (fun y => f y g))
    (g h : Γ) : MeasurableSet {y | h ∈ (scalar N (f y)).atPoint g} :=
  grid_compare N (f := fun y x (_ : Unit) => f y x) (fun x _ => meas x) g h

end DistinctPressure.PacketGain.Probe
