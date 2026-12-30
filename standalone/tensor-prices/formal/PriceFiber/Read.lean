module

public import PriceFiber.Nonzero
public import PriceFiber.Lift
public import PriceFiber.Power

/-! One readout on every color, then one copy in each slot. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
variable {X Y B : Paint (Fin m) a} {f g : Fin m → Table (WittVector p K) V}
variable {M N : Marks a} {x : Table (WittVector p K) V}
variable {ι : Type*} (L : ι → V →ₗ[K] K)
variable {S : Fin n → Paint (Fin m) a}
local notation "G" => Fin m → V
local notation "H" => Fin m → K
local notation "F" => Gen p K (V:=V) (a:=a)

def readings (m : ℕ) (i : ι) : (Fin m → V) →+ (Fin m → K) :=
  axes m (L i).toAddMonoidHom

def target (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (S : Fin n → Paint (Fin m) a) :
    Table (WittVector p K) (Fin n → Fin m → K) :=
  box fun j => vec p K (S j)

theorem colored_image (ha : Fintype.card K = p^a) (hf : Colored F X f)
    (hb : Covers p X B) (i : ι) :
    ∃ b : O, push O (readings L m i) (box f) = b • vec p K B := by
  choose w hw using fun c => word_image ha (L i) (hf c) (hb c)
  refine ⟨∏ c, w c, ?_⟩
  rw [readings,push_box,show (fun c => push O (L i).toAddMonoidHom (f c)) =
    (fun c => w c • basis p K (B c)) from funext hw,box_scale]
  rfl

omit [NeZero a] in
theorem colored_aug (hf : Colored F X f) (hx : 0 < len X) : box f ∈ aug O G := by
  obtain ⟨c,i,hi⟩ := peel_paint hx
  refine box_aug ⟨c,word_aug (hf c) ?_⟩
  by_contra! he
  rw [eq_zero_of_size (Nat.eq_zero_of_le_zero he)] at hi
  simp at hi

theorem colored_lift {l : ℕ} (ha : Fintype.card K = p^a) (hS : ∀ j, 0 < len (S j))
    (hf : Colored F X f) (hl : l ≤ len X) (hb : Covers p X (∑ j, S j)) :
    Lifts l (readings L m) (target p K S) (box f) := by
  obtain ⟨Y,u,hu,hX,hv⟩ := hf.split hp.out.one_lt hb
  refine ⟨box fun j => box (u j),?_,?_,fun i => ?_⟩
  · rw [hX,len_sum] at hl
    exact Ideal.pow_le_pow_right hl (box_power (fun j => colored_power (hv j).1))
  · have hl (j : Fin n) : 0 < len (Y j) := by
      obtain ⟨c,k,hk⟩ := peel_paint (hS j)
      have hz : 0 < size (S j c) := by
        by_contra! he
        rw [eq_zero_of_size (Nat.eq_zero_of_le_zero he)] at hk
        simp at hk
      have ht := ((hv j).2 c).pos hp.out.one_lt hz
      by_contra! he
      rw [zero_len (Nat.eq_zero_of_le_zero he)] at ht
      simp at ht
    rw [polar_box _ (fun j => colored_aug (hv j).1 (hl j)),hu,box_prod]
  · choose b h using fun j => colored_image L ha (hv j).1 ((hv j).2) i
    refine ⟨∏ j, b j,?_⟩
    rw [push_box, show (fun j => push O (readings L m i) (box (u j))) =
      (fun j => b j • vec p K (S j)) from funext h, box_scale]
    rfl

variable [CharP K p]

theorem target_faithful (hS : ∀ j, 0 < len (S j)) (b : O)
    (he : b • polar O n (target p K S) = 0) : b = 0 := by
  rw [target,polar_box _ (fun j => vec_aug (hS j))] at he
  exact tensor_smul_zero b (vec_prod_ne S) he

end PhasePrices.Fiber
