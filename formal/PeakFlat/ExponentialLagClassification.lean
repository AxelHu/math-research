import PeakFlat.ClockLagExponentialSum
import PeakFlat.PisotConjugacyBlocks

/-! Combine repeated exponential bases and discard zero coefficients. The
sole arithmetic classification input now applies precisely to distinct
expanding bases and an actual real sequence with square-summable lags. -/
noncomputable section
namespace PeakFlat.ExponentialLagClassification
open Finset PeakFlat.ClockLagExponentialSum PeakFlat.ClockFrequencyOrbit PeakFlat.DiscreteClockWords
  PeakFlat.PeriodicEdgesFromTraces PeakFlat.DiscreteClockTraceInput PeakFlat.PisotConjugacyBlocks

def PisotTupleClassification : Prop :=
  ∀ (S : Finset ℂ) (c : ℂ→ℂ) (f : ℕ→ℝ),S.Nonempty →
    (∀ z∈S,1<‖z‖ ∧ c z≠0) →
    (∀ n : ℕ,(f n:ℂ)=∑ z∈S,c z*z^n) →
    Summable (fun n : ℕ=>|f n-(round (f n):ℝ)|^2) →
    hasPisotBlocks f

theorem classify_exponential_sum (schema : PisotTupleClassification) {N : ℕ}
    (c z : Fin N→ℂ) (f : ℕ→ℝ) (hZ : ∀ i : Fin N,1<‖z i‖)
    (hEq : ∀ n : ℕ,(f n:ℂ)=∑ i,c i*(z i)^n)
    (hSq : Summable (fun n : ℕ=>|f n-(round (f n):ℝ)|^2)) : hasPisotBlocks f := by
  classical
  let S := (univ : Finset (Fin N)).image z
  let a (w : ℂ) := ∑ j ∈ univ.filter (fun j=>z j=w),c j
  let T := S.filter (fun w=>a w≠0)
  have hSum (n : ℕ) : (f n:ℂ)=∑ w∈T,a w*w^n := by
    rw [hEq]
    have hf (w : ℂ) :
        a w*w^n=∑ j∈univ.filter (fun j : Fin N=>z j=w),c j*(z j)^n := by
      rw [show a w=∑ j∈univ.filter (fun j : Fin N=>z j=w),c j from rfl,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    have hs : ∑ w∈S,a w*w^n=∑ j,c j*(z j)^n := by
      simp only [hf]
      exact Finset.sum_fiberwise_of_maps_to (s:=univ) (t:=S) (g:=z)
        (fun j _ => Finset.mem_image_of_mem z (Finset.mem_univ j)) (fun j=>c j*(z j)^n)
    rw [←hs]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w hw hT
    have H : a w=0 := by
      by_contra hn
      exact hT (Finset.mem_filter.mpr ⟨hw,hn⟩)
    rw [H,zero_mul]
  by_cases ht : T.Nonempty
  · refine schema T a f ht (fun w hw=>?_) hSum hSq
    obtain ⟨hW,ha⟩ := Finset.mem_filter.mp hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hW
    exact ⟨hZ j,ha⟩
  · have hT := Finset.not_nonempty_iff_eq_empty.mp ht
    have H (n : ℕ) : f n=0 := by
      have h := hSum n
      rw [hT,Finset.sum_empty] at h
      exact_mod_cast h
    have E : f=(fun _=>0) := funext H
    rw [E]
    exact zero_hasPisotBlocks

theorem classified_clock_lags {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G I : Type*} [Group G] [Fintype I]
    (schema : PisotTupleClassification) (rep : G→* (V→L[ℝ] V)) (A : G) (v : V)
    (b : I→V) (clk : G→ℤ) [Fintype (K clk)] {r : ℝ} (hr : 0<r) (hr₁ : r<1)
    (hR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) :
    tracesOfSquareSummableIntegerLags (omega rep A v clk) b := by
  apply clock_trace_input_from_pisot_blocks
  intro L _ hSq k i
  obtain ⟨N,c,z,hZ,hEq⟩ := clock_lag_exponential_sum rep A v b clk k i L hr hR
  exact classify_exponential_sum schema c z _ (fun j=>by rw [hZ]; exact (one_lt_inv₀ hr).mpr hr₁)
    hEq (hSq k i)

#print axioms classified_clock_lags
end PeakFlat.ExponentialLagClassification
