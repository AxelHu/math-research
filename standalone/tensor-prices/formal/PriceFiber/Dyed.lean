module

public import PriceFiber.Read

/-! A color exchange preserves every whole-letter projection. -/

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
variable {c d : Fin m} {i : Fin a} {D : Marks a} {y : Table (WittVector p K) V}

omit hp in
theorem dye_covers (c : Fin m) (h : Above p M N) : Covers p (dye c M) (dye c N) := by
  intro d
  by_cases hd : d = c
  · simpa [hd] using h
  · simp only [dye_other hd]
    exact .refl ..

omit [NeZero a] in
theorem color_mul {g : Fin m → Table O V} (h : Colored F X f)
    (t : Colored F Y g) : Colored F (X+Y) (f*g) :=
  fun c => (h c).mul (t c)

omit hp in
theorem covers_add {B' : Paint (Fin m) a} (h : Covers p X B) (t : Covers p Y B') :
    Covers p (X+Y) (B+B') :=
  fun c => (h c).add (t c)

theorem covers_self (p : ℕ) (X : Paint (Fin m) a) : Covers p X X :=
  fun _ => .refl ..

theorem dye_equal (ha : Fintype.card K = p^a)
    (hw : Word F (mark i 1) x) (hy : Word F D y) (h : Above p D (mark i 1))
    (c d : Fin m) (j : ι) :
    push O (readings L m j) (box (here c x * here d y)) =
      push O (readings L m j) (box (here c y * here d x)) := by
  obtain ⟨u,hu⟩ := word_image ha (L j) hw (.refl ..)
  obtain ⟨v,hv⟩ := word_image ha (L j) hy h
  have hslot (l : Fin m) (z : Table O V) :
      push O (readings L m j) (box (here l z)) =
        push O (slot K l) (push O (L j).toAddMonoidHom z) := by
    rw [readings,here_box,push_push,axes_slot,← push_push]
  rw [box_mul,box_mul,map_mul,map_mul,hslot,hslot,hslot,hslot,hu,hv]
  simp only [push_scale,smul_mul_assoc,mul_smul_comm]
  exact smul_comm _ _ _

end PhasePrices.Fiber
