module
public import CommutingLifts.DoublePassShift
public import Mathlib.Tactic.NormNum

/-!
# Divided differences and the three conditions on a two-slot state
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

def h : ℕ → End K V
  | 0 => 0
  | j+1 => A.x * h j + A.y^j

theorem h_zero (m : V) : A.h 0 m = 0 := rfl

theorem hx (j : ℕ) (m : V) : A.h (j+1) m = A.x (A.h j m) + (A.y^j) m := by
  rw [h, LinearMap.add_apply, mul_apply_eq_comp]

theorem hy (j : ℕ) (m : V) : A.h (j+1) m = A.y (A.h j m) + (A.x^j) m := by
  induction j with
  | zero => simp [hx,h_zero]
  | succ j ih =>
    rw [A.hx (j+1), ih, pow_succ' A.y, pow_succ' A.x, mul_apply_eq_comp,
      mul_apply_eq_comp, map_add, commuteAt A.xy]
    conv => rhs; rw [← ih, A.hx, map_add]
    abel

theorem hs (j : ℕ) (m : V) : A.s (A.h j m) = A.h j (A.s m) := by
  induction j with
  | zero => simp [h_zero]
  | succ j ih => rw [A.hx, A.hy j (A.s m), map_add, A.sx, A.syPow, ih]

theorem hx' (j : ℕ) (m : V) : A.h j (A.x m) = A.x (A.h j m) := by
  induction j with
  | zero => simp [h_zero]
  | succ j ih => rw [A.hx, A.hx, map_add, ih, commuteAt (A.xy.pow_right j)]

theorem hy' (j : ℕ) (m : V) : A.h j (A.y m) = A.y (A.h j m) := by
  induction j with
  | zero => simp [h_zero]
  | succ j ih => rw [A.hy, A.hy, map_add, ih, commuteAt (A.xy.symm.pow_right j)]

theorem hdiff (m : V) : A.x (A.h (R+1) m) = A.y (A.h (R+1) m) := by
  have eqn := (A.hx (R+1) m).symm.trans (A.hy (R+1) m)
  simpa [A.xn,A.yn] using eqn

theorem hneg (j : ℕ) {m : V} (h : m ∈ A.neg) : A.h j m ∈ A.neg := by
  rw [A.mem_neg, A.hs, A.mem_neg.mp h, map_neg]

def I : Prop :=
  ∀ m ∈ A.neg, A.x m = A.y m → ∃ w ∈ A.neg, A.h (R+1) w = m

def II : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ R+1 → ∀ m, A.s m = m →
    ((A.x*A.y)^i) m ∈ A.box j j →
    m ∈ ker (A.x^i) ⊔ ker (A.y^i) ⊔ A.box (j-i) (j-i)

def III : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ R+1 → ∀ m ∈ A.neg, m ∈ A.box i j →
    ∃ w ∈ A.neg, m - ((A.x*A.y)^i) w ∈ A.box j j

theorem sxy (i : ℕ) (m : V) :
    A.s (((A.x*A.y)^i) m) = ((A.x*A.y)^i) (A.s m) := by
  rw [A.xy.mul_pow i]
  simp only [mul_apply_eq_comp, sxPow, syPow, commuteAt ((A.xy.pow_left i).pow_right i)]

variable [CharZero K]

theorem twice (m : V) :
    (2:K)⁻¹ • (m+m) = m := by
  rw [← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]

include K in
theorem minusSelf {m : V} (hm : m = -m) : m = 0 := by
  rw [← twice (K := K) m, add_eq_zero_iff_eq_neg.mpr hm, smul_zero]

/-- A symmetric vector in a stable sum plus the alternating part belongs to the sum. -/
theorem symBox {a : ℕ} {m : V} (hs : A.s m = m)
    (h : m ∈ A.neg ⊔ A.box a a) : m ∈ A.box a a := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
  have h' : (u+v) + (u+v) = v + A.s v := by
    conv => lhs; arg 2; rw [← hs]
    rw [map_add, A.mem_neg.mp hu]
    abel
  rw [← twice (K := K) (u+v), h']
  exact (A.box _ _).smul_mem _ ((A.box _ _).add_mem hv (A.box_flip hv))

theorem alt_rep {z : A.Next} (hz : z ∈ A.step.neg) :
    ∃ n ∈ A.neg, ∃ m, z = A.p n m (-A.s m) 0 := by
  obtain ⟨a,b,c,d,rfl⟩ := A.p_surj z
  rw [A.step.mem_neg, A.step_s, A.p_neg, A.p_eq] at hz
  have hd : d ∈ A.lose := by
    have h := hz.2.2.2
    rw [sub_neg_eq_add] at h
    rw [← twice (K := K) d]
    exact A.lose.smul_mem _ h
  refine ⟨a, A.mem_neg.mpr hz.1, b, (A.p_eq ..).mpr ⟨rfl, by simp, ?_, by simpa using hd⟩⟩
  simpa [add_comm] using hz.2.2.1

end Board

end DoublePass

end
end CommutingLifts
