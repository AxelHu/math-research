import ProductFibres.UniformTwo

/-! An expansion keeps the *law* on the left separate from the *fresh
tail* on the right. This permits refinements at different depths on
different arms of a finite stopping partition. -/
noncomputable section
namespace ProductFibres.Stop
open MeasureTheory Set Filter Topology Blocks Splice
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {I : Type*} [Fintype I]

def expands (ν : Measure X) {U : Type*} (law : U → Measure X) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ≥0∞) (u : Fin m → U), ν = ∑ i, p i • law (u i)

variable {U : Type*} (law : U → Measure X)

theorem atomic (u : U) : expands (law u) law :=
  ⟨1,fun _ => 1,fun _ => u,by simp⟩

theorem flatten {ν : Measure X} (ρ : I → Measure X) (p : I → ℝ≥0∞)
    (hν : ν = ∑ i, p i • ρ i)
    (h : ∀ i, expands (ρ i) law) : expands ν law := by
  choose n q u hu using h
  let W := Σ i, Fin (n i)
  let e := (Fintype.equivFin W).symm
  let v (w : W) := u w.1 w.2
  let r (w : W) := p w.1 * q w.1 w.2
  refine ⟨_,r ∘ e,v ∘ e,?_⟩
  calc
    _ = ∑ w : W, r w • law (v w) := by
      rw [hν,Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu,Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
    _ = _ := (Equiv.sum_comp e (fun w => r w • law (v w))).symm

theorem push {μ : Measure X} (p : I → ℝ≥0∞) (f : I → X → X)
    (hf : ∀ i, Measurable (f i)) (hm : μ = ∑ i, p i • μ.map (f i))
    (g : X → X) (hg : Measurable g) :
    μ.map g = ∑ i, p i • μ.map (g ∘ f i) := by
  calc
    _ = (∑ i, p i • μ.map (f i)).map g := congrArg (Measure.map g) hm
    _ = _ := by
      rw [← Measure.sum_fintype,Measure.map_sum hg.aemeasurable,Measure.sum_fintype]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Measure.map_smul,Measure.map_map hg (hf i)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]

def fresh (μ : Measure E) (G : Set (Frame E)) (L t : ℝ)
    (label : E × bounded G L) : Measure E :=
  μ.map (fun x => label.1 + t • label.2.val.val x)

theorem finish {μ : Measure E} {G : Set (Frame E)} {L t : ℝ}
    (h : expands μ (fresh μ G L t)) : stopped μ G L t := by
  obtain ⟨m,p,u,hu⟩ := h
  exact ⟨m,p,fun i => (u i).1,fun i => (u i).2.val,fun i => (u i).2.property,hu⟩

end ProductFibres.Stop
