import EntropyIncrements.Simultaneous
import EntropyIncrements.IntervalLemma

/-!
# Logarithmic lower bound with arbitrary admissible weights

The weighted envelope of a zero-weight term vanishes. Such a term
requires no independent integrability hypothesis.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ}

def Allocation.payment (P : Allocation w) (L : J → ℝ) (j : J) :=
  P.θ j * log (1 + exp (P.h j)*(exp (L j)-1))

namespace RealData

variable (A : RealData w H L) (P : Allocation w)

theorem integrated (j : J) {r : ℝ} (V : Primitive (A.contribution P j) r) :
    P.payment L j ≤ r ∧
      (0 < P.θ j → 0 < P.h j → 0 < L j → Differentiable ℝ (A.part j).M →
        P.payment L j < r) := by
  rcases (P.pos j).eq_or_lt with hz|hp
  · refine ⟨?_,fun h => (h.ne hz).elim⟩
    rw [Allocation.payment,← hz,zero_mul]
    exact V.nonneg (A.contribution_nonneg P j)
  have hV : Primitive (A.maxTest P j).g (r/P.θ j) := by
    have he : (fun t => A.contribution P j t / P.θ j) = (A.maxTest P j).g := by
      funext t
      rw [contribution_eq,mul_div_cancel_left₀ _ hp.ne']
    exact he ▸ V.divide (P.θ j)
  have h := (A.part j).interval (A.maxTest P j) hV (P.length j)
  unfold Allocation.payment
  rw [mul_comm]
  exact ⟨(le_div_iff₀ hp).mp h.1,
    fun _ hh hm hd => (lt_div_iff₀ hp).mp (h.2 hh hm hd)⟩

/-- All choices of shifts, including a strictness criterion for
a single active smooth factor. -/
theorem estimate : (∑ j, P.payment L j) ≤ H ∧
    ∀ j, 0 < P.θ j → 0 < P.h j → 0 < L j → Differentiable ℝ (A.part j).M →
      (∑ i, P.payment L i) < H := by
  have exists_mass (j : J) := Primitive.dominated A.full (A.contribution P j)
    (A.contribution_nonneg P j) (A.each_le P j)
  choose r hr using exists_mass
  let V (j : J) := Classical.choice (hr j)
  have sum_le : (∑ j, r j) ≤ H :=
    (Primitive.sum (s := fun j => (A.contribution P j : ℝ → ℝ)) V).le
      A.full.primitive (A.simultaneous P)
  have hle (j : J) (_ : j ∈ (univ : Finset J)) :
      P.payment L j ≤ r j := (A.integrated P j (V j)).1
  refine ⟨(sum_le_sum hle).trans sum_le,?_⟩
  intro j hp hh hm hd
  exact (sum_lt_sum hle ⟨j,mem_univ j,(A.integrated P j (V j)).2 hp hh hm hd⟩).trans_le sum_le

end RealData
end EntropyIncrements
