import GaussianPins.ExactPins.Bright

/-! A single residual set works for every admissible lattice plan.
There is no dependence on a prescribed dimension or on the alphabet size. -/
noncomputable section
namespace ExactPins
open GaussianPins GaussianPins.Thin Complex Metric MeasureTheory Measure Set

namespace Plan
lemma coord_floor {b : ℂ} (hb : lattice b) :
    (⌊b.re⌋:ℝ)=b.re ∧ (⌊b.im⌋:ℝ)=b.im := by
  obtain ⟨x,y,hx,hy⟩ := hb
  simp [hx,hy]

def key (p : Plan) := (p.m,p.r,p.n,⌊p.b.re⌋,⌊p.b.im⌋)

lemma key_injective : Function.Injective key := by
  intro p q he
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨hm,hr,hn,hx,hy⟩ := he
  have hb : p.b=q.b := by
    apply Complex.ext
    · rw [←(coord_floor p.lat).1,←(coord_floor q.lat).1,hx]
    · rw [←(coord_floor p.lat).2,←(coord_floor q.lat).2,hy]
  cases p
  cases q
  simp only at hm hr hn hb
  subst_vars
  rfl

instance : Countable Plan := key_injective.countable

def aligned (p : Plan) := recurrent (p.sys false).unit p.N

lemma null (p : Plan) {v : Circle} (hv : v∈p.aligned) :
    volume (project v '' (p.sys false).attractor)=0 := by
  have hsmall : (p.sys false).C/((p.sys false).N-1)<1/4 := by
    change 1*(6*(p.m:ℝ))/(p.N-1)<1/4
    simpa only [one_mul] using p.budget
  exact (p.sys false).null_projection (p.sys false).base_as_product p.lat
    (p.digit_lattice false) hsmall hv

end Plan

def common : Set Circle := ⋂ p : Plan, p.aligned

theorem common_residual : IsGδ common ∧ Dense common := by
  have hg (p : Plan) : IsGδ p.aligned := recurrent_Gdelta _ _
  have hd (p : Plan) : Dense p.aligned :=
    recurrent_dense (recurrent_rotation p.rot (p.sys false).base_as_product) (p.sys false).pos
  exact ⟨IsGδ.iInter hg,dense_iInter_of_Gδ hg hd⟩

end ExactPins
