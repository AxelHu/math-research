module
public import CommutingLifts.ModularDefectFlip

/-!
# Any simple triangle in a weighted comparison graph carries the division operator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv MvPolynomial Matrix Cumulants
namespace Board

variable {V L K : Type*} [LinearOrder V] [Field K]
    (A : Stock V L)

variable {a b j : V} {W : Board V}

structure Triangle (W : Board V) (a b j : V) : Prop where
  left : a < b
  right : b < j
  base : W a b = 1
  first : W b j = 0
  last : W a j = 0

def correcting [Fintype V] (K : Type*) [Field K] (W : Board V) (a b : V) : Pol V K :=
  ∏ e : V × V, if e.1 < e.2 ∧ e ≠ (a,b) then (root K e.1 e.2)^(W e.1 e.2) else 1

theorem impose (i j : V) (m : ℕ) {r : Pol V K} (h : root K i j ^ m ∣ r)
    (v : A.Word → Pol V K) : r • v ∈ pair A K i j m := by
  intro u
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub]
  exact dvd_mul_of_dvd_left h _

theorem enforce (i j : V) (v : A.Word → Pol V K) :
    root K i j • v ∈ pair A K i j 1 :=
  impose A i j 1 (by rw [pow_one]) v

omit [LinearOrder V] in
theorem difference (a b j : V) : root K a j - root K b j = root K a b := by
  unfold root
  ring

namespace Triangle

variable (H : Triangle W a b j)

include H in
theorem saturated (v : A.Word → Pol V K)
    (h : (root K a j - root K b j) • v ∈ pair A K b j 1) : v ∈ pair A K b j 1 := by
  rw [difference] at h
  intro w
  have he := h w
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,pow_one] at he
  rw [pow_one]
  have h₁ := H.left
  have h₂ := H.right
  have s : IsRelPrime (root K b j) (root K a b) :=
    Differences.separate _ _ _ _ h₂.ne' h₁.ne' (by grind) (by grind)
  exact s.dvd_of_dvd_mul_left he

include H in
theorem sends (v : A.Word → Pol V K) (h : v ∈ pair A K b j 1) :
    twist A a b K v ∈ pair A K a j 1 := by
  simpa only [swap_apply_right, swap_apply_of_ne_of_ne (H.left.trans H.right).ne' H.right.ne']
    using conjugate A a b h

include H in
theorem returns (v : A.Word → Pol V K) (h : v ∈ pair A K a j 1) :
    twist A a b K v ∈ pair A K b j 1 := by
  simpa only [swap_apply_left, swap_apply_of_ne_of_ne (H.left.trans H.right).ne' H.right.ne']
    using conjugate A a b h

variable [Fintype V]

include H in
theorem divide (v : A.Word → Pol V K) (h : v ∈ W.spl A K) :
    ∃ w ∈ W.spl A K, (root K a j - root K b j) • w =
      correcting K W a b • (v - twist A a b K v) := by
  have hm : v ∈ pair A K a b 1 := by
    rw [← H.base]
    exact (W.test A).mp h a b H.left
  obtain ⟨u,hu,he⟩ := quotient A a b H.left hm
  refine ⟨correcting K W a b • u,?_,?_⟩
  · rw [test]
    intro i l hil
    change _ ∈ pair A K i l (W i l)
    by_cases z : (i,l) = (a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
      rw [H.base]
      exact (pair A K _ _ _).smul_mem _ hu
    apply impose
    unfold correcting
    have hh := Finset.dvd_prod_of_mem
      (fun e : V × V => if e.1 < e.2 ∧ e ≠ (a,b)
        then (root K e.1 e.2)^(W e.1 e.2) else 1) (mem_univ (i,l))
    simpa only [ite_eq_left (show i < l ∧ (i,l) ≠ (a,b) from ⟨hil,z⟩)] using hh
  · rw [difference,smul_comm,he]

def operator (K : Type*) [Field K] (H : Triangle W a b j) :
    Switch (W.spl A K) (pair A K b j 1) (pair A K a j 1)
      (root K b j) (root K a j) (correcting K W a b) where
  ρ := (MvPolynomial.rename (swap a b)).toRingHom
  swap := by
    change MvPolynomial.rename (swap a b) (X j - X b : Pol V K) = X j - X a
    rw [map_sub,rename_X,rename_X,swap_apply_right,
      swap_apply_of_ne_of_ne (H.left.trans H.right).ne' H.right.ne']
  fixed r := by rw [difference]; exact interchange _ _ _
  τ := twist A a b K
  semi := twist_smul A a b
  sends := H.sends A
  returns := H.returns A
  unlock v _ := enforce A b j v
  unlock' v _ := enforce A a j v
  apart := by rw [difference]; exact root_ne H.left
  sat := H.saturated A
  divide := H.divide A

end Triangle

end Board

end ModularDefect

end
end CommutingLifts
