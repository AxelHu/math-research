module

public import PriceDepth.Open
public import PriceWitt.Carry

/-! A single reverse carry costs p times a unit, on every ray. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Depth

open PhasePrices.Fiber Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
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
variable {ι : Type*} (L : ι → V →ₗ[K] K)
local notation "A" => rays p a K V
local notation "D" => Products.columns (rays p a K V) m
local notation "E" => Products.columns (Products.columns (rays p a K V) m) b
variable {t : Tags (Fin m) K} {τ : Tags (Fin b × Fin m) K}
variable {u : Table (WittVector p K) (Fin m → V)}
variable {w : Table (WittVector p K) (Fin b → Fin m → V)}
variable {c : Fin m} {i j : Fin a}


theorem generator_carry (ha : Fintype.card K = p^a) (i : Fin a) :
    Witt.theta p K (p^(i-1).val) ^ p =
      Witt.carry p K • Witt.theta p K (p^i.val) := by
  have hp' := hp.out.one_lt
  have hr := (above_split hp' i).same
  simp only [Same,value_mark,sub_zero,mul_one] at hr
  have h : Witt.ExponentsEq K (p^i.val) (p^(i-1).val * p) :=
    (Witt.ExponentsEq.iff_card ha).mpr (Or.inr ⟨by positivity,by positivity,hr⟩)
  obtain ⟨t,ht,he⟩ := Witt.HasWeight.compare ha (Witt.atom_weight i.val)
    ((Witt.atom_weight (i-1).val).pow p) h (by omega)
  have ht1 : t = 1 := by
    have heq : (p-1) * t = (p-1)*1 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p-1) heq
  rwa [ht1,pow_one] at he

omit [CharP K p] [NeZero a] in
theorem gen_repeated (h : F i x) (d : ℕ) : Word F (mark i d) (x^d) := by
  induction d with
  | zero =>
    rw [pow_zero,show mark i 0 = (0:Marks a) by ext; simp [Spectrum.mark]]
    exact .nil
  | succ d ih =>
    have he : mark i (d+1) = mark i d + mark i 1 := by
      funext j
      by_cases ht : j=i <;> simp [Spectrum.mark,ht]
    rw [he,pow_succ]
    exact ih.snoc h

theorem color_carry (ha : Fintype.card K = p^a) (hx : F i x) :
    Word F (mark (i-1) p) (Witt.carry p K • x) := by
  obtain ⟨v,rfl⟩ := hx
  rw [← push_scale,← generator_carry ha i,map_pow]
  exact gen_repeated ⟨v,rfl⟩ p

end PhasePrices.Depth
