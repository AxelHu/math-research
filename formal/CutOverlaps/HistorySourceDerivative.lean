import CutOverlaps.HistorySourcePoint
import CutOverlaps.HistoryComplexBlocks

/-! The logarithmic derivative of a block at the true coded tail is
the sum of the one-step readings at the original translates. -/
noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {Δ K : Set ℂ} {L : ℕ}

def originalSpeed (φ : A → ℂ → ℂ) (o : ℂ) (x : Path A) : ℝ :=
  bits ‖deriv (φ (x 0)) (codingPoint φ o (shift 1 x))‖

theorem prefix_regular (family : RealMultipliers.OpenFamily Δ φ)
    (n : ℕ) (x : Path A) {z : ℂ} (hz : z ∈ Δ) :
    DifferentiableAt ℂ (composeMaps φ n x) z ∧ deriv (composeMaps φ n x) z ≠ 0 := by
  rw [composed_word]
  set w := List.ofFn (block 0 n x)
  refine ⟨(family.hol w z hz).differentiableAt,?_⟩
  by_cases h : w = []
  · simp [h,RealMultipliers.word]
  exact RealMultipliers.no_critical family.op (family.hol w) (original_word family h).1.inj hz

variable [MeasurableSpace A] [Fintype A] [Nonempty A] {o : ℂ}
    {D : Type*} (r : Realized (product φ : Word A L → ℂ → ℂ) K D)
    (family : RealMultipliers.OpenFamily Δ φ) (sub : K ⊆ Δ) (pos : 0 < L) (ho : o ∈ Δ)

include r family sub pos ho in
theorem prefix_sum (x : Path A) (n : ℕ) :
    bits ‖deriv (composeMaps φ n x) (codingPoint φ o (shift n x))‖ =
      ∑ j ∈ Finset.range n, originalSpeed φ o (shift j x) := by
  induction n with
  | zero => simp [composeMaps,bits]
  | succ n ih =>
    have first : shift n x 0 = x n := by simp [shift]
    have next : shift 1 (shift n x) = shift ((n+1 : ℕ) : ℤ) x := by
      funext i
      simp only [shift]
      congr 1
      omega
    have step := coding_step r family sub pos ho (shift n x)
    rw [first,next] at step
    have hz := sub (coding_mem r family sub pos ho (shift ((n+1 : ℕ) : ℤ) x))
    have prior := prefix_regular family n x ((family.letter (x n)).maps hz)
    have nz := prior.2
    rw [step] at nz
    have diff := ((family.letter (x n)).hol _ hz).differentiableAt
    rw [Finset.sum_range_succ,← ih,originalSpeed,first,next,composeMaps,
      deriv_comp _ prior.1 diff,step,norm_mul,bits,bits,bits,
      Real.log_mul (norm_ne_zero_iff.mpr nz)
        (norm_ne_zero_iff.mpr (family.regular (x n) _ hz)),neg_add,add_div]

include family sub pos ho in
theorem grouped_speed (x : Path A) :
    r.observation.speed (groupWords L x) =
      ∑ j ∈ Finset.range L, originalSpeed φ o (shift j x) := by
  have first : groupWords L x 0 = block 0 L x := by funext i; simp [groupWords,block]
  have next : shift 1 (groupWords L x) = groupWords L (shift L x) := by
    simpa only [Function.comp_apply,one_mul] using congrFun (group_shift (A := A) L 1) x
  rw [Phase.Presentation.speed,first,next,← grouped_point r family sub pos ho,read_product]
  exact prefix_sum r family sub pos ho x L

end CutOverlaps.History
