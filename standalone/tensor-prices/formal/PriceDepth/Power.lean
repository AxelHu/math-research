module

public import PriceDepth.Contract

/-! The depth shift iterates without changing the readouts. -/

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

variable [Fintype V] [Nonempty ι]
local notation "U" => readings L m

open PhasePrices.Attain PhasePrices.Stages
variable [Fintype ι] {φ : (Fin m → V) → UnitAddCircle}



theorem contract_pow (ha : Fintype.card K = p^a) (hb : 0 < b) (k : ℕ)
    (hf : AtMost (fun i => axes (b+k*(p-1)) (U i)) (dd (b+k*(p-1)) φ) (n+k*(p-1))) :
    AtMost (fun i => axes b (U i)) (dd b (p^k • φ)) n := by
  induction k generalizing φ with
  | zero => rw [Nat.zero_mul,add_zero] at hf; simpa using hf
  | succ k ih =>
    rw [pow_succ,mul_smul]
    apply ih
    apply contract L ha (by omega)
    rwa [Nat.succ_mul,← add_assoc,← add_assoc] at hf

theorem contract_joint_pow (ha : Fintype.card K = p^a) (hb : 0 < b) (k : ℕ)
    (hf : Joint U (b+k*(p-1)) φ) : Joint U b (p^k • φ) := by
  induction k generalizing φ with
  | zero => rw [Nat.zero_mul,add_zero] at hf; simpa using hf
  | succ k ih =>
    rw [pow_succ,mul_smul]
    apply ih
    apply contract_joint L ha (by omega)
    rwa [Nat.succ_mul,← add_assoc] at hf

theorem depth_floor (ha : Fintype.card K = p^a)
    (hL : Function.Injective (fun x i => L i x)) (k : ℕ)
    (hf : ¬ Local U (p^k • φ)) : ¬ Joint U (2+k*(p-1)) φ :=
  fun h => hf (first_unchanged ha hL (contract_joint_pow L ha (by decide : 0 < 2) k h))

theorem height_gain (ha : Fintype.card K = p^a) (hb : 0 < b) (k : ℕ)
    (hn : 0 < n) (hd : Height (fun i => axes b (U i)) (dd b (p^k • φ)) n)
    (hu : Height (fun i => axes (b+k*(p-1)) (U i)) (dd (b+k*(p-1)) φ) r) :
    n+k*(p-1) ≤ r := by
  by_contra! hlt
  have h := hd.minimal (contract_pow L (n:=n-1) ha hb k (by
    obtain ⟨a',hl,hh⟩ := hu.1
    exact ⟨a',hl,hh.mono (by omega)⟩))
  omega

end PhasePrices.Depth
