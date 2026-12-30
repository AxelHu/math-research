module

public import PriceFiber.Test

/-! The actual weight labels and the operators distinguishing them. -/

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
variable {b l : ℕ}
local notation "G" => Fin m → V
local notation "H" => Fin m → K
local notation "F" => Gen p K (V:=V) (a:=a)
variable {ι : Type*} (L : ι → V →ₗ[K] K)
local notation "A" => rays p a K V
local notation "D" => Products.columns (rays p a K V) m
local notation "E" => Products.columns (Products.columns (rays p a K V) m) b


def tag (p : ℕ) (K : Type*) [Field K] (X : Paint (Fin m) a) : Tags (Fin m) K :=
  fun c b => b ^ (value p (X c) 0)

def tags (p : ℕ) (K : Type*) [Field K] (Y : Fin b → Paint (Fin m) a) :
    Tags (Fin b × Fin m) K :=
  fun c => tag p K (Y c.1) c.2

def test (c : Fin m) (u : K) : (Fin m → K) →+ (Fin m → K) :=
  oneAxis c (Witt.scale u)

def tests (c : Fin b × Fin m) (u : K) :
    (Fin b → Fin m → K) →+ (Fin b → Fin m → K) :=
  oneAxis c.1 (test c.2 u)

theorem letter_eig (X : Paint (Fin m) a) (z : Table O G)
    (hz : (D).holds X z) (i : ι) (c : Fin m) (u : K) :
    push O (test c u) (push O (readings L m i) z) =
      χ (tag p K X c u) • push O (readings L m i) z := by
  obtain ⟨f,rfl,hf⟩ := hz
  rw [readings,push_box,tag,map_pow]
  exact one_box c (Witt.scale u) _ _ (word_scale _ u (hf c))

theorem array_eig (Y : Fin b → Paint (Fin m) a) (z : Table O (Fin b → G))
    (hz : (E).holds Y z) (i : ι) (c : Fin b × Fin m) (u : K) :
    push O (tests c u) (push O (axes b (readings L m i)) z) =
      χ (tags p K Y c u) • push O (axes b (readings L m i)) z := by
  obtain ⟨f,rfl,hf⟩ := hz
  rw [push_box]
  exact one_box c.1 (test c.2 u) _ _ (letter_eig L _ _ (hf c.1) i _ u)

omit [NeZero a] in
theorem letter_len (X : Paint (Fin m) a) : (D).degree X = len X :=
  (len_eq X).symm

omit [NeZero a] in
theorem array_len (Y : Fin b → Paint (Fin m) a) :
    (E).degree Y = len (∑ j, Y j) := by
  change ∑ j, (D).degree (Y j) = _
  rw [len_sum]
  simp only [letter_len]

end PhasePrices.Fiber
