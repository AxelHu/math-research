module

public import PriceDepth.Top

/-! The full profile for every single-point primary phase. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Depth

open Finset AddMonoidAlgebra PhasePrices.Polar PhasePrices.Fiber

variable {K V ι : Type*} [Field K] [Fintype K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Fintype ι] [Nonempty ι]
variable (L : ι → V →ₗ[K] K)
open scoped Classical

open PhasePrices.Stages PhasePrices.Attain PhasePrices.Spike
variable {p a m k : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "D" => a * Module.finrank K V * m
local notation "U" => readings L m

variable [NeZero a]

theorem spike_profile (ha : Fintype.card K = p^a) (hs : 2 ≤ Module.finrank K V)
    (hm : 0 < m) (hL : Function.Injective (fun x i => L i x))
    {φ : (Fin m → V) → UnitAddCircle} (hf : ¬ Local U φ)
    (b : Fin m → V) (t : UnitAddCircle) (ht : addOrderOf t = p^(k+1)) :
    Profile U (spike b t) (plateau ((D+k)*(p-1)) ((D+k)*(p-1))) := by
  have hp' := hp.out.one_lt
  have ha' := NeZero.pos a
  have hn : 0 < D * (p-1) := by
    have : 0 < Module.finrank K V := by omega
    have : 0 < p-1 := by omega
    positivity
  have hv : addOrderOf (p^k • t) = p := by
    rw [addOrderOf_nsmul_of_dvd (pow_ne_zero _ hp.out.ne_zero)
      (by rw [ht,pow_succ]; exact dvd_mul_right _ _), ht, pow_succ, Nat.mul_div_cancel_left _
          (pow_pos hp.out.pos _)]
  have hl : ¬ Joint U ((D+k)*(p-1)) (spike b t) := by
    rw [add_mul]
    intro hj
    have := contract_joint_pow L ha hn k hj
    rw [spike_nsmul] at this
    exact prime_spike L ha hs hm hL hf b _ hv this
  have hd : DegreeLT ((D+k)*(p-1)+1) (spike b t) := by
    have h := degree_spike ha (Nat.succ_pos k) b t ht
    exact h
  have hd' : 0 < (D+k)*(p-1) := by rw [add_mul]; omega
  refine profile_plateau (plateau_of_endpoints hd' hd (fun h => hl
    (joint_terminal hd' le_rfl h)) ?_) hd'
  exact joint_terminal (Nat.succ_pos _) le_rfl
    (original_to_joint _ ⟨0,local_zero _,by rw [sub_zero]; exact hd⟩)

end PhasePrices.Depth
