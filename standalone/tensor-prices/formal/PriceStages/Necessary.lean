module

public import PriceStages.Drop

/-! Every finite profile of a separating linear family is admissible. -/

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


omit [Fintype K] [Fintype V] [Nonempty ι] hp [CharP K p] in
theorem profile_down (hf : Profile U f h) (hb : 0 < b) : h (b+1) ≤ h b :=
  (hf _ (Nat.succ_pos b)).minimal (joint_mono hb (Nat.le_succ _) (hf _ hb).1)

omit [Fintype K] [Fintype V] hp [CharP K p] in
theorem no_linear (hL : Function.Injective (fun x i => L i x)) (hf : Profile U f h)
    (hb : h 1 ≤ 1) : h 1 = 0 := by
  have hU : Function.Injective (fun x i => U i x) := by
    intro x y he
    exact funext fun c => hL (funext fun i => congrFun (congrFun he i) c)
  obtain ⟨g,hg,hd⟩ := joint_first.mp (hf _ (by decide : 0 < 1)).1
  have hl : Local U f := local_of_degree_two hU ⟨g,hg,hd.mono (by omega)⟩
  exact Nat.eq_zero_of_le_zero ((hf _ (by decide : 0 < 1)).minimal
    (height_zero (local_dd 1 hl)).1)

theorem allowed (ha : Fintype.card K = p^a) (hL : Function.Injective (fun x i => L i x))
    (hf : Profile U f h) (hb : 0 < b) (hd : h (b+1) < h b) :
    Allowed p a m b (h b) := by
  obtain ⟨hl,he,hu|⟨h₂,hm,ht⟩⟩ := drop_bounds ha hb hf hd
  · refine ⟨?_,hl,he,Or.inl hu⟩
    by_contra! hc
    have heq : b = 1 := by omega
    subst b
    rw [upper_single] at hu
    have := no_linear hL hf hu
    omega
  · exact ⟨h₂,hl,he,Or.inr ⟨hm,ht⟩⟩

theorem necessary (ha : Fintype.card K = p^a)
    (hL : Function.Injective (fun x i => L i x)) (hf : Profile U f h) :
    Through p a m (h 1) h := by
  refine ⟨fun j hj => profile_down hf hj, fun j hj => allowed ha hL hf hj,?_⟩
  intro j hj
  have hz : Local (fun i => axes j (U i)) (dd j f) := by
    obtain ⟨g,hg,hd⟩ := (hf _ (by decide : 0 < 1)).1
    exact joint_terminal (by decide : 0 < 1) (by omega) ⟨g,hg,hd.mono hj⟩
  exact Nat.eq_zero_of_le_zero ((hf _ (by omega : 0 < j)).minimal (height_zero hz).1)

end PhasePrices.Stages
