module
public import CommutingLifts.DoubleMarkPolar

/-!
# The middle equations annihilate the double-mark incidence quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace Polar
open PowerBridge.Corner

variable {R I M : Type*} [CommRing R] [Fintype I] [AddCommGroup M] [Module R M]

def annihilator (W : I → I → M) : Ideal R where
  carrier := {x | ∀ i j, x • W i j = 0}
  add_mem' := by
    intro a b ha hb i j
    rw [add_smul, ha i j, hb i j, add_zero]
  zero_mem' := fun _ _ => zero_smul R _
  smul_mem' := by
    intro a b hb i j
    change (a * b) • W i j = 0
    rw [mul_smul, hb i j, smul_zero]

theorem middle {N T : Matrix I I R} {W : I → I → M} (a b : I → R)
    (hc : T*N = N*T) (h : Relations N W)
    (hL : ∀ i j, ∑ t, T i t • W t j = 0) (hR : ∀ i j, ∑ t, T t j • W i t = 0)
    (ha : ∀ j, ∑ i, a i • W i j = 0) (hb : ∀ i, ∑ j, b j • W i j = 0) :
    Annihilator.sides (T*N) a b ⊔ Ideal.span {phi N a b} ≤ annihilator W := by
  have he := exchange h hL hR
  refine sup_le (sup_le ?_ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (pair h a b ha hb)))
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩ k l
    unfold row
    rw [hc, sum_smul]
    calc
      _ = ∑ i, (N*T) k j • a i • W i l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul, (he i j k l).2, smul_comm]
      _ = 0 := by rw [← Finset.smul_sum, ha, smul_zero]
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩ k l
    unfold col
    rw [sum_smul]
    calc
      _ = ∑ j, (T*N) i l • b j • W k j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, mul_smul, (he i j k l).1, smul_comm]
      _ = 0 := by rw [← Finset.smul_sum, hb, smul_zero]

/-- With a pivot every formal entry is proportional to the chosen generator. -/
theorem pivot {N T : Matrix I I R} {W : I → I → M}
    (hc : T*N = N*T) (h : Relations N W)
    (hL : ∀ i j, ∑ t, T i t • W t j = 0) (hR : ∀ i j, ∑ t, T t j • W i t = 0)
    (i j k l : I) : (T*N) i j • W k l = (T*N) k l • W i j := by
  rw [(exchange h hL hR i j k l).1, hc, (exchange h hL hR i l k j).2]

end Polar

end DoubleMark

end
end CommutingLifts
