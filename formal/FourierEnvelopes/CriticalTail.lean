import FourierEnvelopes.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Vanishing weak square tails at the critical shell size

At most C M distinct frequencies occur and each squared coefficient is
at most K / M. The vanishing weak square bound implies a uniformly small
total squared sum on any such set, even for a family of sampling laws.
-/

namespace FourierEnvelopes

noncomputable section
open Finset Filter
open scoped Classical Topology

variable {X A : Type*}

def Vanishing (b : X → A → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
    ∀ t : ℝ, 0 < t → t < τ → ∀ x : X, ∀ F : Finset A,
      (∀ i ∈ F, t < ‖b x i‖^2) → t * F.card ≤ ε

theorem two_levels {u : A → ℂ} {F : Finset A} {t K M : ℝ}
    (ht : 0 < t) (hM : 0 < M) (hp : ∀ i ∈ F, ‖u i‖^2 * M ≤ K) :
    (∑ i ∈ F, ‖u i‖^2) ≤ F.card * t + #{i ∈ F | t < ‖u i‖^2} * (K / M) := by
  calc
    _ ≤ ∑ i ∈ F, (t + if t < ‖u i‖^2 then K/M else 0) := by
      refine sum_le_sum fun i hi => ?_
      split
      · exact (le_div_iff₀ hM).mpr (hp _ hi) |>.trans (le_add_of_nonneg_left ht.le)
      · rename_i h
        simpa using not_lt.mp h
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp

variable {b : X → A → ℂ} {C K : ℝ}

theorem Vanishing.block_bound (hb : Vanishing b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, L < M → ∀ x : X, ∀ F : Finset A,
      F.card ≤ C*M → (∀ i ∈ F, ‖b x i‖^2 * M ≤ K) → (∑ i ∈ F, ‖b x i‖^2) ≤ ε := by
  let η := ε / (2*(C+1))
  have heta : 0 < η := by unfold η; positivity
  let δ := η * ε / (2*(K+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨τ, hτ, ht⟩ := hb δ hd
  refine ⟨η / τ, div_pos heta hτ, ?_⟩
  intro M hL x F hc hp
  have hM : 0 < M := (div_pos heta hτ).trans hL
  have hsmall : η/M < τ := (div_lt_iff₀ hM).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hτ).mp hL)
  let F' := F.filter (fun i => η/M < ‖b x i‖^2)
  have hb' := ht _ (div_pos heta hM) hsmall x F' (fun i hi => (mem_filter.mp hi).2)
  have h₁ : F.card * (η/M) ≤ ε/2 := by
    calc
      _ ≤ ((C+1)*M) * (η/M) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (div_pos heta hM).le
      _ = _ := by unfold η; field_simp
  have h₂ : F'.card * (K/M) ≤ ε/2 := by
    calc
      _ ≤ F'.card * ((K+1)/M) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hM.le)
          (Nat.cast_nonneg _)
      _ = (η/M * F'.card) * ((K+1)/η) := by field_simp
      _ ≤ δ * ((K+1)/η) := mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = _ := by unfold δ; field_simp
  apply (two_levels (div_pos heta hM) hM hp).trans
  exact (add_le_add h₁ h₂).trans (by linarith)

theorem Vanishing.block_tendsto (hb : Vanishing b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) (x : ℕ → X) (F : ℕ → Finset A)
    (hc : ∀ n, (F n).card ≤ C*M n) (hp : ∀ n, ∀ i ∈ F n, ‖b (x n) i‖^2 * M n ≤ K) :
    Tendsto (fun n => ∑ i ∈ F n, ‖b (x n) i‖^2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨L, _, h⟩ := hb.block_bound hC hK (half_pos he)
  filter_upwards [hM.eventually (eventually_gt_atTop L)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  exact (h _ hn _ _ (hc n) (hp n)).trans_lt (half_lt_self he)

end
end FourierEnvelopes
