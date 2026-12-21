import GaussianPins.ExactPins.Residual

/-! Keep both the inverse base and the exact cardinality in the conclusion. -/
noncomputable section
namespace ExactPins
open GaussianPins GaussianPins.Thin Complex Metric MeasureTheory Measure Set
open scoped NNReal ENNReal

def Matched (G : Set Circle) (z : ℂ) (M : ℕ) (s : ℝ≥0) : Prop :=
  ∃ (r : ℝ) (u : Circle) (d e : Fin M → ℂ) (A B : Set ℂ) (μ ν : Measure ℂ),
    0<r ∧ r<1 ∧ DenseRange (fun k : ℕ => u^k) ∧
    (∀ i, lattice (d i)) ∧ (∀ i, lattice (e i)) ∧ lattice z ∧
    z⁻¹ = (r:ℂ)*(u:ℂ) ∧ Regular r u s d A μ ∧ Regular r u s e B ν ∧
    (∀ v∈G, volume (project v '' A)=0 ∧ ν.map (project v) ⟂ₘ volume) ∧
    (∀ v : Circle, ∃ x y : ℝ, x<y ∧ Icc x y ⊆ project v '' B ∧
      Icc x y ⊆ (ν.map (project v)).support)

theorem Matched.pairAt {G : Set Circle} {z : ℂ} {M : ℕ} {s : ℝ≥0}
    (h : Matched G z M s) : PairAt G s := by
  obtain ⟨r,u,d,e,A,B,μ,ν,h⟩ := h
  exact ⟨M,r,u,d,e,A,B,μ,ν,z,h⟩

theorem Plan.matched (p : Plan) {s : ℝ≥0} (hs : 0<s) (he : p.N^(s:ℝ)=p.size) :
    Matched common p.b p.size s := by
  letI : NeZero p.size := ⟨(zero_lt_one.trans p.size_two).ne'⟩
  let D := p.sys false
  let L := p.sys true
  refine ⟨D.N⁻¹,D.unit⁻¹,D.digit,L.digit,D.attractor,L.attractor,D.natural,L.natural,
    inv_pos.mpr D.pos,D.small,D.rotation_dense p.rot,p.digit_lattice false,
    p.digit_lattice true,p.lat,D.linear_part,D.regular hs he (p.spaced false) p.size_two,
    L.regular hs he (p.spaced true) p.size_two,?_,?_⟩
  · intro v hv
    have h := mem_iInter.mp hv p
    exact ⟨p.null h,p.singular h⟩
  · intro v
    obtain ⟨c,hc⟩ := p.interval v
    refine ⟨_,_,?_,hc.trans inter_subset_left,hc.trans inter_subset_right⟩
    have hm : 0<(p.m:ℝ) := by exact_mod_cast (show 0<p.m by have := p.m_two; omega)
    linarith [mul_pos denom_pos (half_pos hm)]

end ExactPins
