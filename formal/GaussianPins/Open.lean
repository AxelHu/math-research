import GaussianPins.Mass

/-!
# Inner cylinder exhaustion of an open subset of the attractor
-/
noncomputable section
open Metric MeasureTheory Measure Set Filter Topology
open scoped NNReal ENNReal
namespace GaussianPins.System
variable {m : ℕ} (S : System m)

def cut (U : Set ℂ) (n : ℕ) : Set ℂ := ⋃ w, ⋃ (_ : S.cyl n w ⊆ U), S.cyl n w

lemma cut_mono (U : Set ℂ) : Monotone (S.cut U) := by
  intro n l h z hz
  obtain ⟨w,hw⟩ := mem_iUnion.mp hz
  obtain ⟨hsub,x,hx,rfl⟩ := mem_iUnion.mp hw
  let w' : Fin l → Fin m := fun i => x i
  refine mem_iUnion.mpr ⟨w',mem_iUnion.mpr ⟨?_,x,fun _ => rfl,rfl⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  apply hsub
  exact ⟨y,fun i => (hy (Fin.castLE h i)).trans (hx i),rfl⟩

lemma exhaust {U : Set ℂ} (hU : IsOpen U) :
    U ∩ S.attractor = ⋃ n, S.cut U n := by
  ext z
  constructor
  · rintro ⟨hz, x,rfl⟩
    obtain ⟨ε,hε,hS⟩ := Metric.isOpen_iff.mp hU _ hz
    have ht := (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt S.hN)).mul_const S.diamBound
    rw [zero_mul] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    let w : Fin n → Fin m := fun i => x i
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨?_,x,fun _ => rfl,rfl⟩⟩⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hS (Metric.mem_ball.mpr ((S.prefix_bound n y x (fun i hi => hy ⟨i,hi⟩)).trans_lt hn))
  · intro hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hn
    obtain ⟨hs,hy⟩ := mem_iUnion.mp hw
    refine ⟨hs hy,?_⟩
    obtain ⟨x,_,rfl⟩ := hy
    exact ⟨x,rfl⟩

variable [NeZero m]

lemma cut_le {a : ℝ} (ha : 0 < a) (hm : S.N ^ a = m)
    {U : Set ℂ} (hU : IsOpen U) (n : ℕ) :
    hausdorffMeasure a (S.cut U n) ≤ hausdorffMeasure a S.attractor * S.natural U := by
  classical
  let I := Finset.univ.filter (fun w => S.cyl n w ⊆ U)
  have e : S.cut U n = ⋃ w ∈ I, S.cyl n w := by simp [cut,I]
  have hsub : (⋃ w ∈ I, symbolic w) ⊆ S.code ⁻¹' U := by
    intro x hx
    obtain ⟨w,hw,hx⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hw).2 ⟨x,hx,rfl⟩
  have hd : (I : Set (Fin n → Fin m)).PairwiseDisjoint symbolic := by
    intro w _ w' _ h
    exact Set.disjoint_left.mpr (fun _ hw hw' => h (funext fun i => (hw i).symm.trans (hw' i)))
  rw [e,natural,Measure.map_apply S.code_continuous.measurable hU.measurableSet]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun w _ => S.cyl_mass ha hm w)).trans ?_
  rw [← Finset.mul_sum,← measure_biUnion_finset hd (fun w _ => symbolic_meas w)]
  exact mul_le_mul_right (measure_mono hsub) _

lemma mass_le_open {a : ℝ} (ha : 0 < a) (hm : S.N ^ a = m)
    {U : Set ℂ} (hU : IsOpen U) :
    hausdorffMeasure a (U ∩ S.attractor) ≤ hausdorffMeasure a S.attractor * S.natural U := by
  rw [S.exhaust hU]
  exact le_of_tendsto (tendsto_measure_iUnion_atTop (S.cut_mono U))
    (Eventually.of_forall (S.cut_le ha hm hU))

end GaussianPins.System
