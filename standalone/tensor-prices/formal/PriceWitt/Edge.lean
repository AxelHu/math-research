module

public import PriceWitt.Classification

/-! Fixed slot characters on the two ends of a scalar edge. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt.Path

open PhasePrices.Polar Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a : ℕ}

variable [Nonempty I] {r : Bool → I → ℕ}

theorem edge_sum (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a)
    (hr : ∀ b i, r b i < a) (k : J → ℕ) (x : J → Bool × I → K) :
    (∑ e ∈ DigitArray.shortest (coordinate K p r) (common K p r) k p a (Fintype.card I),
      e.value x) = slice p (r true) k (fun j i => x j (true,i)) +
      slice p (r false) k (fun j i => x j (false,i)) := by
  have hq (b : Bool) (i : I) : p ^ r b i < Fintype.card K := by
    rw [ha]
    exact Nat.pow_lt_pow_right hp.out.one_lt (hr b i)
  symm
  calc
    _ = ∑ v : Bool × (I → J) with Fits K p (r v.1) k v.2,
        term p (r v.1) v.2 (fun j i => x j (v.1,i)) := by
      simp only [slice, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    _ = _ := by
      refine sum_bij (fun v _ => encode hq v.1 v.2) ?_ ?_ ?_ ?_
      · intro v hv
        apply (DigitArray.mem_shortest _ _ _ _ _ _ _).mpr
        exact ⟨(encode_admissible hq _ _).mpr (mem_filter.mp hv).2, encode_length hq _ _ hr⟩
      · exact fun _ _ _ _ he => encode_injective hq he
      · intro e he
        obtain ⟨he,hn⟩ := (DigitArray.mem_shortest _ _ _ _ _ _ _).mp he
        obtain ⟨b,u,he,hu⟩ := classify ha ha2 hr hq he hn.le
        exact ⟨(b,u),mem_filter.mpr ⟨mem_univ _,hu⟩,he.symm⟩
      intro v _
      exact (encode_value hq _ _ x).symm

/-- The sum of the endpoint slices is a sum of functions of individual
joint letters. Characters may range over any divisible target. -/
theorem edge_local {A : Type*} [AddCommGroup A] [IsDivisibleBy A ℕ]
    (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a) (hr : ∀ b i, r b i < a)
    (k : J → ℕ) (φ : K →+ A) :
    Local (joint (coordinate K p r)) (fun x : J → Bool × I → K =>
      φ (slice p (r true) k (fun j i => x j (true,i)) +
         slice p (r false) k (fun j i => x j (false,i)))) := by
  simp_rw [← edge_sum ha ha2 hr k]
  apply DigitArray.digit_local_atoms _ _ ha (DigitArray.reads_joint _)
    (fun _ he => length_lower ha ha2 hr he)
  intro e he hn
  have hq (b : Bool) (i : I) : p ^ r b i < Fintype.card K := by
    rw [ha]
    exact Nat.pow_lt_pow_right hp.out.one_lt (hr b i)
  obtain ⟨b,u,hb,_⟩ := classify ha ha2 hr hq he hn.le
  rw [hb]
  exact encode_entries hq _ _

end PhasePrices.Witt.Path
