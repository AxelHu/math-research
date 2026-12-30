module
public import CommutingLifts.DoublePassTerminal

/-!
# Every terminal vector extends backwards with one common witness
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Board

theorem x_over {i : ℕ} (hi : R < i) : A.x^i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add, A.xn, zero_mul]

theorem y_over {i : ℕ} (hi : R < i) : A.y^i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add, A.yn, zero_mul]

theorem h_over {v : V} (hv : A.h (R+1) v = 0) {i : ℕ} (hi : R < i) :
    A.h i v = 0 := by
  induction i, hi using Nat.le_induction with
  | base => exact hv
  | succ n hn ih => rw [A.hx, A.y_over hn, ih, map_zero, LinearMap.zero_apply, add_zero]

theorem from_h (b : ℕ) {v : V} (hv : v ∈ A.neg) (ht : A.h (R+1) v = 0) :
    A.Chain b (fun j => A.h (b+j) v) := by
  refine ⟨fun j => A.hneg _ hv, fun j hj => A.h_over ht hj, -v, ?_⟩
  intro j
  rw [← add_assoc, A.hx, map_neg]
  abel

theorem gauge_witness (b : ℕ) (v : V) (j : ℕ) :
    A.x (A.gauge v (b+j)) - A.gauge v (b+(j+1)) =
       (A.y^(b+j)) (A.y (A.s v) - A.x (A.s v)) := by
  rw [← add_assoc, gauge, gauge, pow_succ' A.x, pow_succ A.y, mul_apply_eq_comp,
      mul_apply_eq_comp, map_sub, map_sub, commuteAt (A.xy.pow_right _)]
  abel

theorem from_gauge (b : ℕ) (v : V) :
    A.Chain b (fun j => A.gauge v (b+j)) := by
  refine ⟨?_, ?_, _, A.gauge_witness b v⟩
  · intro j
    rw [A.mem_neg, gauge, map_sub, A.sxPow, A.syPow, A.ss, neg_sub]
  · intro j hj
    rw [gauge, A.x_over hj, A.y_over hj, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero]

theorem reaches {b : ℕ} (hb : b ≤ R) [CharZero K] (hI : A.I) (hII : A.II) :
    (A.chains b).map (LinearMap.proj (R-b)) = A.terminal := by
  ext m
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h := A.in_chains.mp hu
    obtain ⟨v,hv⟩ := h.witness
    have he := hv (R-b)
    rw [h.vanish (R-b+1) (by omega), sub_zero, Nat.add_sub_of_le hb] at he
    exact ⟨h.alt _, v, he.symm⟩
  · intro hm
    obtain ⟨t,ht,ht',v,e⟩ := A.decomposition hI hII hm
    refine ⟨_, (A.chains b).add_mem (A.in_chains.mpr (A.from_h b ht ht'))
      (A.in_chains.mpr (A.from_gauge b v)), ?_⟩
    change A.h (b+(R-b)) t + A.gauge v (b+(R-b)) = m
    rw [Nat.add_sub_of_le hb, e]

end Board

end DoublePass

end
end CommutingLifts
