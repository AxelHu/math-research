import ConditionalPowers.TorusChart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! In orthonormal coordinates the Lebesgue torus cell is an actual
fundamental domain, including the one-sided boundary conventions. -/
noncomputable section
namespace ConditionalPowers.TorusCell
open MeasureTheory Set Function TorusChart
open scoped Topology

variable {W I : Type*} [Fintype I] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

def cell (b : OrthonormalBasis I ℝ W) (a : I→ℝ) : Set W :=
  {x | ∀ i, b.toBasis.equivFun x i ∈ Ioc (a i) (a i+1)}

theorem cell_measurable (b : OrthonormalBasis I ℝ W) (a : I→ℝ) : MeasurableSet (cell b a) := by
  have hM : Measurable b.toBasis.equivFun := b.toBasis.equivFun.toContinuousLinearEquiv.continuous.measurable
  rw [show cell b a = b.toBasis.equivFun ⁻¹' Set.pi univ (fun i => Ioc (a i) (a i+1)) from by
    ext x; simp [cell]]
  exact hM (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioc)

theorem ioc_fundamental (b : OrthonormalBasis I ℝ W) (a : I→ℝ) :
    IsAddFundamentalDomain (lattice b) (cell b a) (volume : Measure W) := by
  classical
  let e := b.toBasis.equivFun
  have hE (x : W) : x∈lattice b ↔ ∀ i, ∃ k : ℤ, (k:ℝ)=e x i := by
    rw [lattice,b.toBasis.mem_span_iff_repr_mem ℤ x]
    rfl
  refine IsAddFundamentalDomain.mk' (cell_measurable b a).nullMeasurableSet ?_
  intro x
  have hex (i : I) : ∃! k : ℤ, e x i+k • (1:ℝ)∈Ioc (a i) (a i+1) :=
    existsUnique_add_zsmul_mem_Ioc (by norm_num : (0:ℝ)<1) (e x i) (a i)
  choose k hk using hex
  let z0 : W := e.symm (fun i => (k i:ℝ))
  have hz0 (i : I) : e z0 i = (k i:ℝ) :=
    congrFun (e.apply_symm_apply (fun i => (k i:ℝ))) i
  let z : lattice b := ⟨z0,(hE z0).mpr (fun i => ⟨k i,(hz0 i).symm⟩)⟩
  refine ⟨z,?_,?_⟩
  · intro i
    change e (z0+x) i∈Ioc (a i) (a i+1)
    rw [map_add,Pi.add_apply,hz0,add_comm (↑(k i):ℝ) (e x i)]
    simpa only [zsmul_one] using (hk i).1
  · intro z' hz'
    apply Subtype.ext
    apply e.injective
    funext i
    rcases (hE (z':W)).mp z'.2 i with ⟨j,hj⟩
    have hj' : e x i+j • (1:ℝ)∈Ioc (a i) (a i+1) := by
      have H := hz' i
      change e ((z':W)+x) i∈Ioc (a i) (a i+1) at H
      rw [map_add,Pi.add_apply,← hj,add_comm (↑j:ℝ) (e x i)] at H
      simpa only [zsmul_one] using H
    rw [hz0,← hj,(hk i).2 j hj']

theorem coord_measurePreserving (b : OrthonormalBasis I ℝ W) :
    MeasurePreserving b.toBasis.equivFun (volume : Measure W) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp I).comp b.measurePreserving_repr

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- Translates of the half-open coordinate cell are genuinely
disjoint, not merely disjoint up to null sets. -/
theorem cell_no_overlap (b : OrthonormalBasis I ℝ W) (a : I→ℝ)
    (x : W) (hx : x∈cell b a) (z : lattice b)
    (hy : x+(z:W)∈cell b a) : z=0 := by
  apply Subtype.ext
  apply b.toBasis.equivFun.injective
  funext i
  have hz : (z:W)∈Submodule.span ℤ (range b.toBasis) := z.2
  rcases (b.toBasis.mem_span_iff_repr_mem ℤ (z:W)).mp hz i with ⟨k,hk⟩
  have H₁ := hx i
  have H₂ := hy i
  change b.toBasis.equivFun (x+(z:W)) i ∈ Ioc (a i) (a i+1) at H₂
  have hz' : b.toBasis.equivFun (z:W) i = (k:ℝ) := hk.symm
  rw [map_add,Pi.add_apply,hz'] at H₂
  have H₃ : -1 < (k:ℝ) ∧ (k:ℝ)<1 := by
    constructor <;> linarith [H₁.1,H₁.2,H₂.1,H₂.2]
  have k0 : k=0 := by
    have lo : -1<k := by exact_mod_cast H₃.1
    have hi : k<1 := by exact_mod_cast H₃.2
    omega
  rw [hz',k0]
  simp

end ConditionalPowers.TorusCell
