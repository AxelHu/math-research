module

public import PriceDepth.Table
public import PriceDescent.Bridge

/-! A single filtered Witt lift descends to a single filtered integral lift. -/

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


variable {X₀ Y₀ : Type*} [AddCommGroup X₀] [AddCommGroup Y₀] [Fintype X₀] [Nonempty ι]

omit [Fintype K] in
theorem descend (U : ι → X₀ →+ Y₀)
    (hcard : ∃ s : ℕ, Fintype.card X₀ = p^s) (hn : 0 < n) (hb : 0 < b)
    {y : Table ℤ X₀} (hy : ∀ i, push ℤ (U i) y = 0)
    {z : Table O (Fin b → X₀)} (hz : z ∈ aug O _ ^ n)
    (ht : ∀ i, push O (axes b (U i)) z = 0)
    (he : mapRingHom X₀ (Int.castRingHom O) y = polar O b z) :
    ∃ v ∈ aug ℤ (Fin b → X₀) ^ n, (∀ i, push ℤ (axes b (U i)) v = 0) ∧
      y = polar ℤ b v := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let : CharZero O := charZero_of_injective_ringHom (witt_int_injective K)
  obtain ⟨s,hs⟩ := hcard
  let k := s * (j + (n-1))
  obtain ⟨e,he1⟩ := witt_additive_residue (p := p) K k
  obtain ⟨u,hu,hbal,hmu⟩ := balanced_residue e (fun i => axes (j+1) (U i)) hn hz ht
  have hmod : modTable X₀ (p^k) (y - polar ℤ (j+1) u) = 0 := by
    have h := congrArg (addCoeff X₀ e) he
    rw [addCoeff_cast e he1,addCoeff_polar,hmu] at h
    unfold modTable at h ⊢
    rw [map_sub,polar_change,h,sub_self]
  obtain ⟨v,hv⟩ := mod_dvd _ hmod
  have hzero (i : ι) : push ℤ (U i) v = 0 := by
    have h : (p^k : ℕ) • push ℤ (U i) v = 0 := by
      rw [← map_nsmul,← hv,map_sub,hy,polar_push,hbal,map_zero,sub_self]
    exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨t,ht',htbal,hpt⟩ := filtered_correction (j := j) U hn hzero
  refine ⟨t+u,add_mem ht' hu,fun i => ?_,?_⟩
  · rw [map_add,htbal,hbal,add_zero]
  · rw [map_add,hpt,hs,← pow_mul]
    exact sub_eq_iff_eq_add.mp hv

end PhasePrices.Depth
