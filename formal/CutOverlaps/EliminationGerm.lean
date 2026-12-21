import CutOverlaps.EliminationWords

/-! Continue graph equations from any set accumulating
at a point of the core. The auxiliary coordinate is set
to zero throughout. -/

noncomputable section
open MvPolynomial Set Filter Topology
namespace CutOverlaps.Elimination
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {I J U S : Set ℂ}

def Seed (g : A → ℂ → ℂ) (I : Set ℂ) : Prop :=
  ∃ x ∈ I, ∃ S, Letters g S ∧ ∃ᶠ y in 𝓝[≠] x, y ∈ S

theorem analytic (p : Poly) {w : ℂ → Fin 3 → ℂ}
    (smooth : ∀ i, AnalyticOnNhd ℂ (fun z => w z i) U) :
    AnalyticOnNhd ℂ (fun z => eval (w z) p) U := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact fun _ _ => analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (smooth i)

theorem Seed.extension (s : Seed g I) (r : RegularSystem g I J) (conn : IsPreconnected I) :
    ∃ U, IsOpen U ∧ I ⊆ U ∧ U ⊆ J ∧ Letters g U := by
  obtain ⟨x,hx,S,letters,frequent⟩ := s
  let U := connectedComponentIn (interior J) x
  have inside : I ⊆ U := conn.subset_connectedComponentIn hx r.inside
  have sub : U ⊆ J := (connectedComponentIn_subset _ _).trans interior_subset
  have op : IsOpen U := isOpen_interior.connectedComponentIn
  refine ⟨U,op,inside,sub,?_⟩
  intro i
  obtain ⟨d,p,ne,size,eq⟩ := letters i
  refine ⟨d,p,ne,size,?_⟩
  let w (z : ℂ) := ![z,g i z,0]
  have diff : DifferentiableOn ℂ (g i) U :=
    fun _ hz => (r.differentiable _ (sub hz)).differentiableWithinAt
  have smooth : ∀ j, AnalyticOnNhd ℂ (fun z => w z j) U := by
    intro j
    fin_cases j
    · exact fun _ _ => analyticAt_id
    · exact diff.analyticOnNhd op
    exact fun _ _ => analyticAt_const
  have zero : AnalyticOnNhd ℂ (fun _ => (0:ℂ)) U := fun _ _ => analyticAt_const
  have same := (analytic p smooth).eqOn_of_preconnected_of_frequently_eq zero
    isPreconnected_connectedComponentIn (inside hx) (frequent.mono eq)
  exact fun z hz => same hz

end CutOverlaps.Elimination
