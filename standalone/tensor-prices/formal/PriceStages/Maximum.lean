module

public import PriceStages.Endpoint

/-! Simultaneous two-way realization of the sharp degree spectrum. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Stages

open PhasePrices.Polar PhasePrices.Fiber PhasePrices.Spectrum PhasePrices.Attain Finset
open scoped Classical

variable {p a m n b r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → V →ₗ[K] K}
variable {f : (Fin m → V) → UnitAddCircle} {h : ℕ → ℕ}
local notation "U" => Fiber.readings L m


theorem sharp (ha : Fintype.card K = p^a) (hr : 2 ≤ r) :
    ∃ (X : Type) (_ : Fintype X) (S : Finset (X → K)), 2 ≤ Fintype.card X ∧ Frame S ∧
      ∀ m n, 0 < m → (Possible p a m r n ↔
        ∃ f, (∀ x, p • f x = (0:UnitAddCircle)) ∧ Pair (Attain.readings m S) f r n) := by
  obtain ⟨X,hX,S,hx,hS,hP⟩ := universal ha hr
  obtain ⟨t⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_⟩ := hS.basis_readout t
  let _ : Nonempty S := ⟨i⟩
  refine ⟨X,hX,S,hx,hS,fun m n hm => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨g,hg,he⟩ := hP m n hm h
    exact ⟨g,hg,of_orders (lt_of_lt_of_le (by omega : 0 < r) h.1) (orders_of_exact he)⟩
  rintro ⟨g,_,hg⟩
  exact possible_of_pair (L:=fun j : S => Attain.row j.val) (m:=m) ha hr hg

def top (p a m r : ℕ) [NeZero a] :=
  if m = 1 then upper p a r else max (upper p a r) (r + p^a - 1)

theorem upper_degree (ha : Fintype.card K = p^a)
    (hf : Joint U (r+1) f) : AtMost U f (top p a m r) := by
  refine degree_limit L f ha (Nat.succ_pos _) ?_ hf
  intro s hs d _ hdr _
  refine ⟨lt_of_le_of_lt ((strict_upper hp.out.pos a).monotone hdr) ?_,?_⟩
  · exact lt_of_le_of_lt (by unfold top; split <;> omega) hs
  intro hd c e hne
  have hce : c.val ≠ e.val := fun he => hne (Fin.ext he)
  unfold top at hs
  split at hs <;> omega

theorem first_unchanged (ha : Fintype.card K = p^a)
    (hL : Function.Injective (fun x i => L i x)) (hf : Joint U 2 f) : Local U f := by
  have hU : Function.Injective (fun x i => U i x) := by
    intro x y he
    exact funext fun c => hL (funext fun i => congrFun (congrFun he i) c)
  refine local_of_degree_two hU (degree_limit L f ha (by decide : 0 < 2) ?_ hf)
  intro s hs d hd he _
  have : d = 1 := by omega
  rw [this]
  exact ⟨by rw [upper_single]; omega,by omega⟩

end PhasePrices.Stages
