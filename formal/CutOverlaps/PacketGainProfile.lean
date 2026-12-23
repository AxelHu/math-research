import CutOverlaps.PacketGainJointLimit
import CutOverlaps.PacketGainInterpolation
import CutOverlaps.PacketGainSource

/-! A witness for Profile.Supported made of the homogeneous limits
of actual finite entropies and mutual informations. A zero error
here is an assertion about the limits only. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain.Source
open Cells Line

variable {K : Set unitInterval} (q : Source K)

theorem limits (compact : IsCompact K) (live : K.Nonempty) :
    ∃ H : ℕ → ℝ, Profile.Grid H ∧ 0 < q.data.lyapunov ∧
      (∀ v : ℕ, Tendsto (fun n : ℕ =>
        entropyOf (bernoulli q.ν) (location q.model (v*n)) / n) atTop (𝓝 (H v))) ∧
      (∀ v : ℕ, H v ≤ (dimH K).toReal * v) ∧
      (∀ j : ℕ, ∃ P : Profile.Prefix H q.data.information q.data.lyapunov 0 j,
        ∀ v : ℕ, Tendsto (fun n : ℕ =>
          Chunk.gain (bernoulli q.ν) (location q.model (v*n)) (j*n) / n) atTop
            (𝓝 (P.info v))) := by
  let s := q.model.observation
  let p := bernoulli q.ν
  obtain ⟨d⟩ := distortion q.model q.sys
  have ne : Line.segment.Nonempty := ⟨0,origin⟩
  have pos := s.lyapunov_positive d ne q.model.contains p
  have nn := (s.projection_bounds p).1
  have unit : s.ratio p ≤ 1 := by simpa using s.ratio_cap d ne q.model.contains p
  have low : 0 ≤ s.ratio p := div_nonneg nn pos.le
  have above : s.ratio p ≤ (dimH K).toReal := by
    have h := q.below compact live
    change (seen q.model).pointInfo p 1 ≤ (dimH K).toReal * exponent q.f p at h
    rw [first_info,exponent_eq q.ν q.model] at h
    exact (div_le_iff₀ pos).mpr h
  have info : q.data.information = s.projectionEntropy p := first_info q.ν q.model
  have lyap : q.data.lyapunov = s.lyapunov p := exponent_eq q.ν q.model
  rw [info,lyap]
  refine ⟨fun v => v * s.ratio p,?_,pos,scaled_entropy q.model p q.sys,?_,?_⟩
  · refine ⟨by simp,fun i j le => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) low,?_⟩
    intro v
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add le_rfl unit
  · intro v
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left above (Nat.cast_nonneg v)
  · intro j
    obtain ⟨P,e⟩ := exact_delay pos nn j
    refine ⟨P,fun v => ?_⟩
    rw [e]
    exact scaled_gain q.model p q.sys j v

theorem supported (compact : IsCompact K) (live : K.Nonempty) :
    Profile.Supported q.data (dimH K).toReal := by
  obtain ⟨H,grid,pos,_,upper,witness⟩ := q.limits compact live
  refine ⟨H,⟨grid,pos,0,?_⟩,0,fun v => (upper v).trans_eq (add_zero _).symm⟩
  intro j _
  obtain ⟨P,_⟩ := witness j
  exact ⟨P⟩

end DistinctPressure.PacketGain.Source
