import EntropySecondOrder.Signal

/-!
# A finite section of the posterior moment matrix

A test is specified by the projection identities it obeys. This lets us
use shifted and split observations without identifying their underlying
function spaces.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

variable {Ω : Type*} [Fintype Ω]

structure Table (S : Signal Ω) where
  mark : ℕ → Ω → H
  projected : ∀ k j, S.pair (mark k) (mark j) = S.coeff (mark j) k
  constant : mark 0 = fun _ => mode 0

namespace Table
variable {S : Signal Ω} (T : Table S) {d : ℕ}

def Test (F : Ω → H) := ∀ k, S.pair (T.mark k) F = S.coeff F k

theorem mark_test (n : ℕ) : T.Test (T.mark n) := fun k => T.projected k n

def synth (v : V d) : Ω → H := ∑ i, v i • T.mark (degree i)

def entry (i j : ℕ) := S.coeff (T.mark j) i

def K (d : ℕ) : V d →L[ℝ] V d := build (fun i j => T.entry (degree i) (degree j))

theorem mark_centered (n : ℕ) (hn : n ≠ 0) : S.coeff (T.mark n) 0 = 0 := by
  rw [← T.projected,S.pair_symm,T.projected,T.constant,S.coeff_pair,
    S.pair_const,S.mean_const,mode_inner,if_neg hn]

theorem coeff_synth (n : ℕ) (v : V d) :
    S.coeff (T.synth v) n = ∑ j, v j * T.entry n (degree j) := by
  rw [S.coeff_pair,S.pair_symm,synth,S.pair_sum]
  exact sum_congr rfl fun j _ => congrArg (v j * ·)
    ((S.pair_symm _ _).trans (S.coeff_pair _ _).symm)

theorem synth_centered (v : V d) : S.coeff (T.synth v) 0 = 0 := by
  rw [T.coeff_synth]
  exact sum_eq_zero fun j _ => by
    unfold entry
    rw [T.mark_centered (degree j) (Nat.succ_ne_zero _),mul_zero]

theorem synth_test (v : V d) : T.Test (T.synth v) := by
  intro k
  rw [T.coeff_synth,S.pair_symm,synth,S.pair_sum]
  exact sum_congr rfl fun j _ => congrArg (v j * ·)
    ((S.pair_symm _ _).trans (T.projected _ _))

theorem synth_pair (v : V d) {F : Ω → H} (hF : T.Test F) :
    S.pair (T.synth v) F = ⟪v,S.block d F⟫ := by
  rw [synth,S.pair_sum,dot]
  exact sum_congr rfl fun i _ => congrArg (v i * ·) (hF _)

theorem synth_coeff (v : V d) : S.block d (T.synth v) = T.K d v := by
  apply PiLp.ext
  intro i
  rw [S.block_apply,T.coeff_synth,K,build_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem synth_energy (v w : V d) : S.pair (T.synth v) (T.synth w) = ⟪v,T.K d w⟫ := by
  rw [T.synth_pair v (T.synth_test w),T.synth_coeff]

theorem contraction (d : ℕ) : Contraction (T.K d) where
  symm v w := by
    rw [real_inner_comm w,← T.synth_energy,← T.synth_energy,S.pair_symm]
  square v := by
    rw [← T.synth_energy v v,← T.synth_coeff v]
    exact S.block_bound _ _

theorem first (d : ℕ) : (frame d).x (T.K d) = S.pair (T.mark 1) (T.mark 1) := by
  rw [frame_x,K,build_apply,T.projected]
  simp [axis_apply,mul_ite,entry]

theorem projection (v : V d) {F : Ω → H} (hF : T.Test F) :
    2 * ⟪v,S.block d F⟫ - S.pair F F ≤ ⟪v,T.K d v⟫ := by
  have h := S.pair_nonneg (T.synth v - F)
  rw [S.pair_sub,S.pair_sub_right,S.pair_sub_right,S.pair_symm F (T.synth v),
    T.synth_energy,T.synth_pair v hF] at h
  linarith only [h]

end Table
end EntropySecondOrder
