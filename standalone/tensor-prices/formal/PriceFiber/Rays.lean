module

public import PriceFiber.Columns

/-! Power filtrations are spanned by products on scalar rays. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
variable {X Y B : Paint (Fin m) a} {f g : Fin m → Table (WittVector p K) V}
variable {M N : Marks a} {x : Table (WittVector p K) V}
variable {b l : ℕ}
local notation "G" => Fin m → V
local notation "H" => Fin m → K
local notation "F" => Gen p K (V:=V) (a:=a)


def rays (p a : ℕ) [Fact p.Prime] (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] : Products (WittVector p K) V (Marks a) where
  degree := ⟨⟨size,size_zero⟩,size_add⟩
  holds := Word (Gen p K)
  empty := .nil
  mul h h' := h.mul h'

local notation "A" => rays p a K V

theorem ray_step (ha : Fintype.card K = p^a) (v : V) :
    step O v ∈ (A).span 1 := by
  have h : push O (line K v) (step O (1:K)) = step O v := by
    rw [push_step]
    change step O ((1:K) • v) = _
    rw [one_smul]
  rw [← h]
  refine Witt.aug_induction ha
    (P := fun z => push O (line K v) z ∈ (A).span 1)
    ?_ ?_ ?_ ?_ _ (step_mem _)
  · intro j hj
    have hgen : F ⟨j,hj⟩ (push O (line K v) (Witt.theta p K (p^j))) := ⟨v,rfl⟩
    exact (A).mem_span (atom hgen) (show 1 ≤ size (mark (⟨j,hj⟩ : Fin a) 1) by simp)
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro c x hx
    rw [push_scale]
    exact Submodule.smul_mem _ c hx
  · intro x y hx hy
    rw [map_mul]
    exact (A).times_one hx hy

theorem letter_gen (ha : Fintype.card K = p^a) {z : Table O G}
    (hn : 0 < n) (hz : z ∈ aug O G ^ n) : z ∈ ((A).columns m).span n :=
  ((A).columns m).all_steps ((A).all_columns (ray_step ha)) hn hz

theorem array_gen (ha : Fintype.card K = p^a) {z : Table O (Fin b → G)}
    (hn : 0 < n) (hz : z ∈ aug O (Fin b → G) ^ n) :
    z ∈ (((A).columns m).columns b).span n :=
  (((A).columns m).columns b).all_steps
    (((A).columns m).all_columns ((A).all_columns (ray_step ha))) hn hz

end PhasePrices.Fiber
