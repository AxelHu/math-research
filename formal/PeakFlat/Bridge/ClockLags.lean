import PeakFlat.Bridge.Rounding
import PeakFlat.FiniteTraceCompletion
import PeakFlat.ClockFrequencyOrbit

/-! Actual neutral-word lag certificates. The real adjoint orbit has a
finite-dimensional space of translates, so no diagonalization, number
field construction or Pisot classification is needed here. -/

noncomputable section
namespace PeakBridge
open Filter Topology Finset
open PeakFlat.FiniteTraceCompletion PeakFlat.DiscreteClockTraceInput
  PeakFlat.ClockFrequencyOrbit PeakFlat.DiscreteClockWords PeakFlat.PeriodicEdgesFromTraces
open scoped RealInnerProductSpace

theorem rounding_approximation {f : ℕ → ℝ} (hf : FiniteShifts f)
    (h : Summable (fun n => |f n-(round (f n):ℝ)|^2)) :
    ∃ q : ℝ, 0<q ∧ q<1 ∧ Nonempty (Approximation f q) := by
  obtain ⟨q,C,hp,hq,hC,h'⟩ := rounding_error_geometric hf h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h'
  let B := C + (1/2:ℝ)/q^N
  have hb : C ≤ B := le_add_of_nonneg_right (by positivity)
  have hB : 0 ≤ B := hC.trans hb
  refine ⟨q,hp,hq,⟨⟨1,B,fun n => (round (f n):ℝ),one_pos,hB,
    fun n => ⟨_,by rw [Nat.cast_one,div_one]⟩,fun n => ?_⟩⟩⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h0 : (1/2:ℝ) / q^N ≤ B := le_add_of_nonneg_left hC
  refine (abs_sub_round _).trans ?_
  calc
    (1/2:ℝ) = (1/2:ℝ) / q^N * q^N := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ B*q^n := mul_le_mul h0 (pow_le_pow_of_le_one hp.le hq.le (le_of_not_ge hn))
      (by positivity) hB

variable {V G I : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem clock_inner_finite_shifts (rep : G →* (V →L[ℝ] V)) (A : G) (v b : V)
    (clk : G → ℤ) (k : K clk) :
    FiniteShifts (fun n : ℕ => inner ℝ b (omega rep A v clk n k)) := by
  let F : V →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun w n => inner ℝ b (omega rep A w clk n k)
      map_add' := by
        intro w u
        funext n
        simp only [omega,map_add,inner_add_right,Pi.add_apply]
      map_smul' := by
        intro c w
        funext n
        simp only [omega,map_smul,real_inner_smul_right,RingHom.id_apply,Pi.smul_apply,
          smul_eq_mul] }
  refine ⟨LinearMap.range F,F.finiteDimensional_range,fun n => ?_⟩
  refine ⟨(rep (A^(-(n:ℤ)))).adjoint v,?_⟩
  funext i
  change inner ℝ b (omega rep A ((rep (A^(-(n:ℤ)))).adjoint v) clk i k) =
    inner ℝ b (omega rep A v clk (↑(i+n:ℕ)) k)
  have he : A^(-((i+n:ℕ):ℤ))*k.val = A^(-(n:ℤ))*(A^(-(i:ℤ))*k.val) := by
    rw [← mul_assoc,← zpow_add]
    congr 2
    omega
  unfold omega
  rw [he,map_mul rep (A^(-(n:ℤ))),ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_comp]
  rfl

theorem actual_lag_finite_shifts (rep : G →* (V →L[ℝ] V)) (A : G) (v : V)
    (b : I → V) (clk : G → ℤ) (k : K clk) (i : I) (L : ℕ) :
    FiniteShifts (phaseLag (omega rep A v clk) b L k i) := by
  have h := clock_inner_finite_shifts rep A v (b i) clk k
  simpa only [translateSeq,Nat.cast_add,phaseLag] using h.sub (h.shift L)

theorem clock_lags_geometric [Fintype I] (rep : G →* (V →L[ℝ] V)) (A : G) (v : V)
    (b : I → V) (clk : G → ℤ) [Fintype (K clk)] :
    tracesOfSquareSummableIntegerLags (omega rep A v clk) b := by
  apply arithmetic_input_of_trace_blocks
  intro L _ hs k i
  exact rounding_approximation (actual_lag_finite_shifts rep A v b clk k i L) (hs k i)

end PeakBridge
