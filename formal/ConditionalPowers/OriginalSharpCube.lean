import ConditionalPowers.OriginalAhlforsSharp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic
noncomputable section
open Function Set Metric MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalSharpCube
open OriginalAhlforsSharp
def m:Measure ℝ:=volume.restrict (Icc 0 1)
instance :IsProbabilityMeasure m:=⟨by simp [m,Real.volume_Icc]⟩
theorem interval (x:ℝ) (hx:x∈Icc 0 1) {r:ℝ} (hr:0<r) (h:r≤1/2):
    r≤m.real (ball x r) ∧ m.real (ball x r)≤2*r:=by
  have eq:m.real (ball x r)=volume.real (ball x r ∩ Icc 0 1):=by rw [Measure.real,m,Measure.restrict_apply measurableSet_ball];rfl
  rw [eq]
  constructor
  · by_cases lo:x≤1/2
    · have sub:Ioo x (x+r) ⊆ ball x r∩Icc 0 1:=by
        intro y hy;rw [Real.ball_eq_Ioo];exact ⟨⟨by linarith [hy.1],hy.2⟩,⟨by linarith [hx.1,hy.1],by linarith [hy.2]⟩⟩
      have v:=measureReal_mono (μ:=volume) sub (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
      rw [Real.volume_real_Ioo_of_le (by linarith)] at v;linarith
    · have sub:Ioo (x-r) x ⊆ ball x r∩Icc 0 1:=by
        intro y hy;rw [Real.ball_eq_Ioo];exact ⟨⟨hy.1,by linarith [hy.2]⟩,⟨by linarith [hy.1],by linarith [hy.2,hx.2]⟩⟩
      have v:=measureReal_mono (μ:=volume) sub (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
      rw [Real.volume_real_Ioo_of_le (by linarith)] at v;linarith
  · exact (measureReal_mono (μ:=volume) inter_subset_left measure_ball_lt_top.ne).trans_eq (Real.volume_real_ball hr.le)
def cube (v:ℕ):Set (Fin v→ℝ):=univ.pi fun _=>Icc 0 1
def law (v:ℕ):Measure (Fin v→ℝ):=Measure.pi (fun _=>m)
instance (v:ℕ):IsProbabilityMeasure (law v):=by dsimp [law];infer_instance
theorem carried (v:ℕ):∀ᵐ x ∂law v,x∈cube v:=by
  change cube v∈ae (law v)
  apply (mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi fun _=>measurableSet_Icc)).mpr
  change (Measure.pi (fun _:Fin v=>m)) (univ.pi fun _=>Icc (0:ℝ) 1)=1
  rw [Measure.pi_pi]
  have z:m (Icc 0 1)=1:=by simp [m,Real.volume_Icc]
  simp [z]
theorem bounds (v:ℕ):Bounds (law v) (cube v) (v:ℝ):=by
  refine ⟨1,2^v,1/2,zero_lt_one,by positivity,by norm_num,?_⟩
  intro x hx r hr h
  have each (i:Fin v):r≤m.real (ball (x i) r) ∧ m.real (ball (x i) r)≤2*r:=interval _ (hx i (mem_univ i)) hr h
  have eq:(law v).real (ball x r)=∏ i,m.real (ball (x i) r):=by rw [Measure.real,law,ball_pi x hr,Measure.pi_pi,ENNReal.toReal_prod];rfl
  rw [eq,one_mul,Real.rpow_natCast]
  constructor
  · simpa using Finset.prod_le_prod (s:=Finset.univ) (fun (_:Fin v) _=>hr.le) (fun i _=>(each i).1)
  · simpa [mul_pow] using Finset.prod_le_prod (s:=Finset.univ) (fun (_:Fin v) _=>measureReal_nonneg) (fun i _=>(each i).2)
#print axioms interval
#print axioms carried
#print axioms bounds
end ConditionalPowers.OriginalSharpCube
