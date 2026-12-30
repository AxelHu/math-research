module
public import CommutingLifts.DoublePassBalance

/-!
# Normal form for the last free entry of an alternating chain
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

theorem both_zero {u : V} (h : A.II) (hu : ((A.x * A.y)^R) u = 0) :
    u + A.s u ∈ ker (A.x^R) ⊔ ker (A.y^R) := by
  have hi := h R (R+1) (by omega) le_rfl (u + A.s u) (by rw [map_add, A.ss, add_comm])
    (by rw [map_add, ← A.sxy, hu, map_zero, add_zero]; exact zero_mem _)
  rw [show R+1-R=1 by omega] at hi
  refine (show _ ≤ ker (A.x^R) ⊔ ker (A.y^R) from sup_le le_rfl ?_) hi
  rw [box, pow_one, pow_one]
  apply sup_le_sup
  · rintro _ ⟨v, rfl⟩
    rw [mem_ker, ← mul_apply_eq_comp, ← pow_succ, A.xn, LinearMap.zero_apply]
  · rintro _ ⟨v, rfl⟩
    rw [mem_ker, ← mul_apply_eq_comp, ← pow_succ, A.yn, LinearMap.zero_apply]

variable [CharZero K]

theorem replacement (h : A.II) {m : V} (hm : m ∈ A.terminal) :
    ∃ u ∈ A.neg, A.x m = (A.y^R) u ∧ A.y m = (A.x^R) u := by
  obtain ⟨u, hu⟩ : A.x m ∈ range (A.y^R) := hm.2
  have hu0 : ((A.x * A.y)^R) u = 0 := by
    rw [A.xy.mul_pow, mul_apply_eq_comp, hu, ← mul_apply_eq_comp, ← pow_succ, A.xn]
    rfl
  obtain ⟨c,hc,d,hd,he⟩ := Submodule.mem_sup.mp (A.both_zero h hu0)
  let v := (2:K)⁻¹ • (d + A.s c)
  have hv : v + A.s v = u + A.s u := by
    dsimp [v]
    rw [map_smul, map_add, A.ss, ← smul_add, show d + A.s c + (A.s d + c) =
        c + d + A.s (c + d) by rw [map_add]; abel, he, map_add, A.ss, add_comm (A.s u) u,
        twice]
  have hz : (A.y^R) v = 0 := by
    dsimp [v]
    rw [map_smul, map_add, ← A.sxPow, mem_ker.mp hc, mem_ker.mp hd, map_zero, add_zero,
      smul_zero]
  have ha : u-v ∈ A.neg := by
    rw [A.mem_neg, map_sub, ← add_eq_zero_iff_eq_neg]
    rw [show A.s u - A.s v + (u - v) = (u + A.s u) - (v + A.s v) by abel, hv, sub_self]
  have he' : A.x m = (A.y^R) (u-v) := by rw [map_sub, hu, hz, sub_zero]
  refine ⟨u-v, ha, he', ?_⟩
  have ht := congrArg A.s he'
  rw [A.sx, A.syPow, A.mem_neg.mp hm.1, A.mem_neg.mp ha, map_neg, map_neg] at ht
  exact neg_injective ht

def gauge (w : V) (j : ℕ) := (A.x^j) w - (A.y^j) (A.s w)

theorem decomposition (hI : A.I) (hII : A.II) {m : V} (hm : m ∈ A.terminal) :
    ∃ t ∈ A.neg, A.h (R+1) t = 0 ∧ ∃ v, m = A.h R t + A.gauge v R := by
  obtain ⟨u,hu,hx,hy⟩ := A.replacement hII hm
  have hd : A.x (m + A.h R u) = A.y (m + A.h R u) := by
    rw [map_add, map_add, hx, hy, add_comm, add_comm ((A.x^R) u), ← A.hx, ← A.hy]
  obtain ⟨w, hw, hw'⟩ :=
    hI _ (A.neg.add_mem hm.1 (A.hneg R hu)) hd
  let v := (2:K)⁻¹ • w
  have hv : v ∈ A.neg := A.neg.smul_mem _ hw
  have hh : A.h (R+1) v + A.h (R+1) v = m + A.h R u := by
    rw [← map_add, ← hw']
    dsimp only [v]
    rw [← smul_add, twice]
  have hxt : A.x v + A.y v - u ∈ A.neg := by
    rw [A.mem_neg, map_sub, map_add, A.sx, A.sy, A.mem_neg.mp hu, A.mem_neg.mp hv,
      map_neg, map_neg]
    abel
  refine ⟨_, hxt, ?_, v, ?_⟩
  · rw [map_sub, map_add, A.hx', A.hy', ← A.hdiff, ← map_add, hh, map_add, hx, add_comm,
      ← A.hx, sub_self]
  · rw [map_sub, map_add, A.hx', A.hy', gauge, A.mem_neg.mp hv, map_neg]
    have he : A.x (A.h R v) + (A.y^R) v + (A.y (A.h R v) + (A.x^R) v) =
        m + A.h R u := by rw [← A.hx, ← A.hy, hh]
    rw [← add_sub_cancel_right m (A.h R u), ← he]
    abel

end Board

end DoublePass

end
end CommutingLifts
