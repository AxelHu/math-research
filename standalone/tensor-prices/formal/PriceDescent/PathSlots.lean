module

public import PriceDescent.SlotProducts
public import PriceDescent.Path

/-! A common positive character profile gives a joint obstruction on a
scalar path, with no loss of representative degree. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open Finset
variable {p : ℕ} [hp : Fact p.Prime] {a d : ℕ}
variable {K : Type*} [Field K] [Fintype K]
variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "O" => WittVector p K
local notation "X" => Fin a × I → K

def pathSlotBlock (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (w : Fin a → I → ℕ) (u : Fin a → I → Fin d) (b : Fin a) :
    Table (WittVector p K) (Fin d → Fin a × I → K) :=
  blockTable p (fun i => (slot _ (u b i)).comp (blockAxis b i)) (w b)

def pathSlotTable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (w : Fin a → I → ℕ) (u : Fin a → I → Fin d) :
    Table (WittVector p K) (Fin d → Fin a × I → K) :=
  ∑ b, (-1 : WittVector p K) ^ b.val • pathSlotBlock p K w u b

theorem pathSlotTable_mem (w : Fin a → I → ℕ) (u : Fin a → I → Fin d) :
    pathSlotTable p K w u ∈ aug O (Fin d → X) ^ Fintype.card I := by
  unfold pathSlotTable
  refine Ideal.sum_mem _ fun b _ => ?_
  rw [smul_unit]
  exact Ideal.mul_mem_left _ _ (blockTable_mem _ _)

theorem polar_pathSlotTable (w : Fin a → I → ℕ) (u : Fin a → I → Fin d)
    (hu : ∀ b, Function.Surjective (u b)) :
    polar O d (pathSlotTable p K w u) = pathTable p K w := by
  rw [pathSlotTable,map_sum,pathTable]
  refine sum_congr rfl fun b _ => ?_
  rw [polar_scale]
  congr 1
  simp only [pathSlotBlock,blockTable,← push_push]
  exact polar_onto _ (hu b) _ (fun _ => push_aug _ (Witt.theta_mem _ _ _))

theorem pathSlotBlock_projection (w : Fin a → I → ℕ) (u : Fin a → I → Fin d)
    (b : Fin a) (c : X) :
    push O (axes d (formOf c)) (pathSlotBlock p K w u b) =
      WittVector.teichmuller p (blockValue p w b c) •
        ∏ i, push O (slot K (u b i)) (Witt.theta p K (p ^ w b i)) := by
  simp only [pathSlotBlock,blockTable,map_prod,push_push,← AddMonoidHom.comp_assoc,axes_slot]
  simp only [AddMonoidHom.comp_assoc,blockAxis,formOf_single]
  simp only [← push_push,Witt.eigen (pow_pos hp.out.pos _),push_scale,prod_smul,
    blockValue,map_prod,map_pow]

variable [CharP K p]

theorem pathSlotTable_balanced (ha : Fintype.card K = p^a) (w : Fin a → I → ℕ)
    (u : Fin a → I → Fin d) (k : Fin d → ℕ)
    (hu : ∀ b, Witt.Path.Fits K p (w b) k (u b))
    (c : X) (hc : PathRow p w c) :
    push O (axes d (formOf c)) (pathSlotTable p K w u) = 0 := by
  rw [pathSlotTable,map_sum]
  rcases hc with h | ⟨b,t,hnext,hpair,hmiss⟩
  · exact sum_eq_zero fun j _ => by
      rw [push_scale,pathSlotBlock_projection,h,WittVector.teichmuller_zero,zero_smul,smul_zero]
  have hbt : b ≠ t := fun h => by rw [h] at hnext; omega
  rw [← sum_subset (subset_univ ({b,t} : Finset (Fin a))) (fun j _ hj => ?_)]
  · rw [sum_pair hbt,push_scale,push_scale,pathSlotBlock_projection,pathSlotBlock_projection,hpair,
      slot_product_eq ha _ _ _ _ k (hu b) (hu t),← hnext,pow_succ,
      mul_neg_one,neg_smul,add_neg_cancel]
  · simp only [mem_insert,mem_singleton,not_or] at hj
    rw [push_scale,pathSlotBlock_projection,hmiss j hj.1 hj.2,
      WittVector.teichmuller_zero,zero_smul,smul_zero]

/-- No local correction lowers the degree at a joint order admitting
one common profile of positive slot characters. -/
theorem path_joint_degree [Nonempty I] {J : Type*} [Fintype J]
    (ha : Fintype.card K = p^a) (w : Fin a → I → ℕ) (hw : ∀ b i, w b i < a)
    (k : Fin d → ℕ) (hk : ∀ j, 0 < k j)
    (hfit : ∀ b, ∃ u, Witt.Path.Fits K p (w b) k u)
    (c : J → Fin a × I → K) (hc : ∀ j, PathRow p w (c j))
    (b : Fin a) (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0) :
    ¬ ∃ g, Local (fun j => axes d (formOf (c j))) g ∧
      DegreeLT (Fintype.card I) (dd d (ψ ∘ blockValue p w b)-g) := by
  choose u hu using hfit
  have hs (t : Fin a) : Function.Surjective (u t) := by
    intro j
    by_contra! h
    exact (hk j).ne' ((hu t j).zero.mp (by simp [h]))
  have hdeg (t : Fin a) (i : I) : p ^ w t i < Fintype.card K := by
    rw [ha]
    exact Nat.pow_lt_pow_right hp.out.one_lt (hw t i)
  have he : dd d (ψ ∘ blockValue p w b) = ψ ∘ dd d (blockValue p w b) :=
    funext fun _ => eval_character ψ _ _
  rw [he]
  refine witt_no_lower_degree_of_homogeneous _ _ Fintype.card_pos
    (pathSlotTable_mem w u) ?_ ?_ ψ hψ
  · intro z
    obtain ⟨v,hv⟩ := path_multiplier (p := p) w z
    let U := AddMonoidHom.mulLeft v
    have hscl (x : X) : blockValue p w b (U x) = z * blockValue p w b x := by
      change blockValue p w b (v*x) = _
      rw [blockValue_mul,hv]
    refine ⟨axes d U,dd_homogeneous _ _ _ hscl,fun j => ?_⟩
    unfold U
    rw [axes_comp,formOf_mul]
    exact pathSlotTable_balanced ha w u k hu _ ((hc j).mul hv)
  · rw [pairing_dd,polar_pathSlotTable _ _ hs]
    exact pathTable_detect _ _ hdeg

end PhasePrices.Polar
