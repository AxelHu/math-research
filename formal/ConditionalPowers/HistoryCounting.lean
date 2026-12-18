import ConditionalPowers.Histories
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Counting retained, constrained histories for all possible final
cells. The state may record the full history, so all test choices can
be predictable functions of the history and prescribed cell. -/
noncomputable section
namespace ConditionalPowers.HistoryCounting
open Finset Real
variable {ι C : Type*} [Fintype ι] [Fintype C]

def charge (J k d ρ : ℝ) (q : Fin 3) : ℝ :=
  if q=0 then 0 else if q=1 then J*(k-ρ) else J*(k+d)

theorem cell_counting (p z : C→ℕ→ι→ℝ) (K : C→ℕ→ι→ι→ℝ)
    (tag : C→ℕ→ι→ι→Fin 3) (S : C→Finset ι) (J k d ρ δ B : ℝ)
    (hB : 0≤B) (hp : ∀ a n i,0≤p a n i)
    (h0 : ∀ a, ∑ i,p a 0 i*exp (z a 0 i)≤1)
    (hrec : ∀ a n j,p a (n+1) j=∑ i,p a n i*K a n i j)
    (hinc : ∀ a n i j, K a n i j≠0 →
      z a (n+1) j-z a n i=charge J k d ρ (tag a n i j))
    (hCap : ∀ a n i q, (∑ j with tag a n i j=q,K a n i j)≤
      B*exp (-charge J k d ρ q)) (N : ℕ)
    (hS : ∀ a i, i∈S a → (N:ℝ)*J*(k+δ)≤z a N i)
    (L : ℝ) (hL : (Fintype.card C:ℝ)≤L*exp ((N:ℝ)*J*k)) :
    (∑ a, ∑ i∈S a,p a N i)≤L*(3*B)^N*exp (-(N:ℝ)*J*δ) := by
  classical
  have hStep (a : C) (n : ℕ) (i : ι) :
      (∑ j,K a n i j*exp (z a (n+1) j-z a n i))≤3*B := by
    refine le_trans ?_ (three_charges (K a n i) (tag a n i) (charge J k d ρ) (hCap a n i))
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    by_cases hj : K a n i j=0
    · simp [hj]
    · rw [hinc a n i j hj]
  have hBound (a : C) := path_information (p a) (z a) (K a)
    (B:=3*B) (by positivity) (hp a) (h0 a) (hrec a) (hStep a) N
  calc
    _ ≤ ∑ _a : C,(3*B)^N*exp (-((N:ℝ)*J*(k+δ))) :=
      sum_le_sum fun a _ => filtered_paths (p a N) (z a N) (hp a N) (S a) (hS a) (hBound a)
    _ = (Fintype.card C:ℝ)*((3*B)^N*exp (-((N:ℝ)*J*(k+δ)))) := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (L*exp ((N:ℝ)*J*k))*((3*B)^N*exp (-((N:ℝ)*J*(k+δ)))) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      calc
        _ = L*(3*B)^N*(exp ((N:ℝ)*J*k)*exp (-((N:ℝ)*J*(k+δ)))) := by ring
        _ = _ := by rw [← exp_add]; congr 1; ring

theorem log_scale_absorbs_count (N : ℕ) {B J δ : ℝ}
    (hB : 0<3*B)
    (h : log (3*B)≤J*δ/2) :
    (3*B)^N*exp (-(N:ℝ)*J*δ)≤exp (-(N:ℝ)*J*δ/2) := by
  rw [← exp_log hB,← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤(N:ℝ) by positivity)]

/-- At most one residual block only changes the power bound by a factor
independent of M. -/
theorem residual_time_power (N : ℕ) {M J δ : ℝ} (hM : 0<M) (hδ : 0≤δ)
    (hN : log M≤J*((N:ℝ)+1)) :
    exp (-(N:ℝ)*J*δ)≤exp (J*δ)*M^(-δ) := by
  rw [Real.rpow_def_of_pos hM,← exp_add]
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hN hδ]

end ConditionalPowers.HistoryCounting
