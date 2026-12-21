import CutOverlaps.GrowthPlane

/-! For real systems the quotient need only be specified on
the original interval. Equality there is enough to continue
the reduced identities through the comparison domain. -/

noncomputable section
open Set Filter Topology Polynomial MobiusOverlaps.Cuts
namespace CutOverlaps.Growth
open Components Geometric Lift

variable {A : Type*} {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ}

def RealQuotients (f : A → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ i, ∃ P Q : ℂ[X], ∀ x ∈ I,
    Q.eval (x:ℂ) ≠ 0 ∧ (f i x:ℂ) = P.eval (x:ℂ) / Q.eval (x:ℂ)

theorem RealQuotients.line (letters : RealQuotients f I) (t : Trace f g I) :
    Quotients g (Lift.line I) := by
  intro i
  obtain ⟨P,Q,valid⟩ := letters i
  refine ⟨P,Q,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [t.eq i x hx]
  exact valid x hx

variable [MeasurableSpace A] {r : Realized f I Unit} {q : Realized g J Unit}

theorem RealQuotients.germs (letters : RealQuotients f I) (h : Aligned r q) :
    Germs g q.core := by
  obtain ⟨x,hx⟩ := h.nontrivial
  have mem : (x:ℂ) ∈ Lift.line I := ⟨x,interior_subset hx,rfl⟩
  refine ⟨x,h.inside mem,fun i => ?_⟩
  obtain ⟨P,Q,reduced,eq⟩ := (letters.line h.trace).reduced ⟨_,mem⟩ i
  refine ⟨P,Q,reduced,?_⟩
  apply Lift.often
  have near : ∀ᶠ y in 𝓝 x, y ∈ I := mem_interior_iff_mem_nhds.mp hx
  filter_upwards [near] with y hy
  exact eq y ⟨y,hy,rfl⟩

end CutOverlaps.Growth
