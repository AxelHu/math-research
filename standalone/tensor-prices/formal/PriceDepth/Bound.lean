module

public import PriceDepth.Single

/-! Order alone bounds all entries on a fixed list, attained by any spike. -/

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


variable {φ : (Fin m → V) → UnitAddCircle}

omit [Nonempty ι] in
theorem order_ceiling (ha : Fintype.card K = p^a) (ht : Local U (p^(k+1) • φ)) :
    AtMost U φ ((D+k)*(p-1)) := by
  obtain ⟨u,hu,he⟩ := ht.root (pow_ne_zero _ hp.out.ne_zero)
  exact ⟨u,hu,degree_alphabet ha (Nat.succ_pos k) (φ-u)
    (by rw [smul_sub,he,sub_self])⟩

omit [Nonempty ι] in
theorem ceiling_profile (ha : Fintype.card K = p^a) (ht : Local U (p^(k+1) • φ))
    {h : ℕ → ℕ} (hh : Profile U φ h) (b : ℕ) (hb : 0 < b) :
    h b ≤ plateau ((D+k)*(p-1)) ((D+k)*(p-1)) b := by
  have h₁ := order_ceiling L ha ht
  unfold plateau
  split
  · exact (hh b hb).minimal (original_to_joint b h₁)
  obtain ⟨y,hy,hd⟩ := original_to_joint b h₁
  refine (hh b hb).minimal (height_zero (joint_terminal hb le_rfl ?_)).1
  exact ⟨y,hy,hd.mono (by omega)⟩

end PhasePrices.Depth
