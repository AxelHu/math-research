import EntropySecondOrder.Variational

/-!
# Transport of observations under a Gaussian splitting

All posterior modes at the old time are tested against all posterior
modes at the new time. The two consequences are a comparison of first
coefficients and a lower bound for a finite matrix increment.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

variable {Ω : Type*} [Fintype Ω]
namespace Table
variable {S : Signal Ω} (T : Table S) {d : ℕ}

open EntropyIncrements.Gauss.Correlated Signal

def Transfer (U : Table S) (B : Pair) :=
  ∀ j l, U.Test (column B l (T.mark j))

theorem test_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) {F : ι → Ω → H}
    (hF : ∀ i, T.Test (F i)) : T.Test (∑ i, x i • F i) := by
  intro k
  rw [S.coeff_pair,S.pair_symm,S.pair_sum,
    S.pair_symm (fun _ => mode k),S.pair_sum]
  apply sum_congr rfl
  intro i _
  rw [S.pair_symm,(hF i) k,S.coeff_pair,S.pair_symm (fun _ => mode k)]

variable {T U : Table S} {B : Pair}

theorem Transfer.synth (h : T.Transfer U B) (v : V d) (l : ℕ) :
    U.Test (column B l (T.synth v)) := by
  have he : column B l (T.synth v) = ∑ i, v i • column B l (T.mark (degree i)) := by
    funext a
    simp only [Table.synth,Signal.column,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]
  rw [he]
  exact U.test_sum _ (fun i => h _ _)

theorem Transfer.best (h : T.Transfer U B) (r : ℝ) (v : V d) (l : ℕ) :
    U.Test (column B l (T.best r v)) :=
  h.synth _ _

theorem Transfer.retained (h : T.Transfer U B) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (v : V d) (hx : 0 < (frame d).x (U.A d r)) :
    ∑ i : I d, ((i.val:ℝ)+1) * B.ρ^2 * (1-B.ρ^2)^i.val * (T.A d r v i)^2 ≤
        (frame d).x (U.A d r) * ⟪v,T.A d r v⟫ := by
  let F := T.best r v
  have he (i : I d) : S.coeff (column B i.val F) 1 ^ 2 =
      ((i.val:ℝ)+1) * B.ρ^2 * (1-B.ρ^2)^i.val * (T.A d r v i)^2 := by
    rw [S.column_coeff,mul_pow,Normal.weight_first,add_comm 1 i.val,← T.best_block]
    rfl
  apply le_of_mul_le_mul_left _ hr
  rw [mul_sum,mul_left_comm r,← T.best_cost hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.part_cost B d hr.le hr' F) hx.le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← he i]
  exact U.first_bound hr (h.best r v i.val) hx

theorem column_all (B : Pair) (F : Ω → H) (d : ℕ) :
    ∑ i : I d, (S.coeff (column B 1 F) i.val)^2 ≤
       S.pair (column B 1 F) (column B 1 F) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => S.coeff (column B 1 F) k ^ 2) (d+1)]
  apply le_trans _ (S.kept_bound d (column B 1 F))
  rw [Signal.kept,sum_range_succ _ (d+1)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem Transfer.increment (h : T.Transfer U B) (v : V d) :
    2 * (∑ i : I d, v i * (B.ρ^(degree i) * (T.K d v i))) - ⟪v,T.K d v⟫ +
      (∑ i : I d, ((i.val:ℝ)+1) * (1-B.ρ^2) * (B.ρ^2)^i.val * (T.K d v i)^2) ≤
        ⟪v,U.K d v⟫ := by
  let F := T.synth v
  have h₀ : ⟪v,S.block d (column B 0 F)⟫ =
      ∑ i : I d, v i * (B.ρ^(degree i) * (T.K d v i)) := by
    rw [dot]
    apply sum_congr rfl
    intro i _
    rw [S.block_apply,S.column_coeff,Normal.weight_zero,Nat.add_zero,← T.synth_coeff]
    rfl
  have h₁ := column_all (S := S) B F d
  have he (i : I d) :
      S.coeff (column B 1 F) i.val ^ 2 =
        ((i.val:ℝ)+1) * (1-B.ρ^2) * (B.ρ^2)^i.val * (T.K d v i)^2 := by
    rw [S.column_coeff,mul_pow,Normal.weight_right,← T.synth_coeff]
    rfl
  simp_rw [he] at h₁
  have h₂ := S.column_energy B (range 2) F
  rw [sum_range_succ,sum_range_one] at h₂
  have h₃ := U.projection v (h.synth v 0)
  rw [← h₀,← T.synth_energy v v]
  change 2 * ⟪v,S.block d (column B 0 F)⟫ - S.pair F F + _ ≤ _
  change 2 * ⟪v,S.block d (column B 0 F)⟫ -
    S.pair (column B 0 F) (column B 0 F) ≤ _ at h₃
  linarith only [h₁,h₂,h₃]

end Table
end EntropySecondOrder
