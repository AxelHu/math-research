import ConditionalPowers.LatticePeriodization
import Mathlib.Topology.Algebra.Group.Quotient

/-! The coordinate map to the actual unit torus is an open
quotient by the period lattice. -/
noncomputable section
namespace ConditionalPowers.TorusChart
open Set Function UnitAddTorus LatticePeriodization
open scoped Topology Pointwise

variable {W I : Type*} [Fintype I] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

def lattice (b : OrthonormalBasis I ℝ W) : Submodule ℤ W :=
  Submodule.span ℤ (range b.toBasis)

def chart (b : OrthonormalBasis I ℝ W) (x : W) : UnitAddTorus I :=
  fun i => (b.toBasis.equivFun x i : UnitAddCircle)

theorem chart_isOpenQuotient (b : OrthonormalBasis I ℝ W) :
    IsOpenQuotientMap (chart b) := by
  let e := b.toBasis.equivFun.toContinuousLinearEquiv
  have Q (i : I) : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap Q).comp e.toHomeomorph.isOpenQuotientMap

omit [FiniteDimensional ℝ W] in
theorem chart_eq_iff (b : OrthonormalBasis I ℝ W) (x y : W) :
    chart b x = chart b y ↔ x-y∈lattice b := by
  rw [lattice,b.toBasis.mem_span_iff_repr_mem ℤ (x-y)]
  constructor
  · intro h i
    have E := congrFun h i
    change ((b.toBasis.equivFun x i : ℝ):UnitAddCircle) =
      ((b.toBasis.equivFun y i : ℝ):UnitAddCircle) at E
    have H := QuotientAddGroup.eq_iff_sub_mem.mp E
    rcases AddSubgroup.mem_zmultiples_iff.mp H with ⟨k,hk⟩
    refine ⟨k,?_⟩
    simpa only [map_sub,Finsupp.sub_apply,Module.Basis.equivFun_apply,zsmul_one] using hk
  · intro h
    funext i
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rcases h i with ⟨k,hk⟩
    apply AddSubgroup.mem_zmultiples_iff.mpr
    exact ⟨k,by simpa only [chart,Module.Basis.equivFun_apply,zsmul_one,map_sub,Finsupp.sub_apply] using hk⟩

/-- Literal continuous torus lift of the locally finite
Schwartz-cutoff periodization. -/
theorem exists_periodizedTorus (b : OrthonormalBasis I ℝ W) [DiscreteTopology (lattice b)]
    (f : W→ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ F : C(UnitAddTorus I,ℂ), ∀ x, F (chart b x)=periodize (lattice b) f x := by
  let q := chart b
  have hq := chart_isOpenQuotient b
  let r := surjInv hq.surjective
  have hr : RightInverse r q := rightInverse_surjInv hq.surjective
  let F : UnitAddTorus I→ℂ := fun u => periodize (lattice b) f (r u)
  have E (x : W) : F (q x)=periodize (lattice b) f x := by
    have hx : r (q x)-x ∈ lattice b := (chart_eq_iff b _ _).mp (hr (q x))
    let k : lattice b := ⟨_,hx⟩
    have H := periodize_periodic (lattice b) f k x
    rw [show x+(k:W)=r (q x) by dsimp only [k]; abel] at H
    exact H
  refine ⟨⟨F,hq.isQuotientMap.continuous_iff.mpr ?_⟩,E⟩
  change Continuous (fun x => F (q x))
  simpa only [E] using periodize_continuous (lattice b) f hf hs

end ConditionalPowers.TorusChart
