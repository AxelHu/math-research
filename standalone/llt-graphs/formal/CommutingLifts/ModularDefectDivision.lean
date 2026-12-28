module
public import CommutingLifts.ModularDefectFrame

/-!
# Divided differences, the two fiber identities and their scalar error
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open MvPolynomial Matrix

variable {K σ V : Type*} [Field K]

/-- Old tests M and two new tests L, L'. Multiplication by x or y imposes
the corresponding new test. The correcting polynomial P repairs only old tests. -/
structure Switch (M L L' : Space σ K V) (x y P : Pol σ K) where
  ρ : Pol σ K →+* Pol σ K
  swap : ρ x = y
  fixed : ∀ r, y - x ∣ r - ρ r
  τ : (V → Pol σ K) →+ (V → Pol σ K)
  semi : ∀ r v, τ (r • v) = ρ r • τ v
  sends : ∀ v ∈ L, τ v ∈ L'
  returns : ∀ v ∈ L', τ v ∈ L
  unlock : ∀ v ∈ M, x • v ∈ L
  unlock' : ∀ v ∈ M, y • v ∈ L'
  apart : y - x ≠ 0
  sat : ∀ v, (y - x) • v ∈ L → v ∈ L
  divide : ∀ v ∈ M, ∃ w ∈ M, (y - x) • w = P • (v - τ v)

namespace Switch
variable {M L L' : Space σ K V} {x y P : Pol σ K}
    (S : Switch M L L' x y P) {v w : V → Pol σ K}

def T (v : V → Pol σ K) :=
  if h : v ∈ M then (S.divide v h).choose else 0

theorem inside (h : v ∈ M) : S.T v ∈ M := by
  rw [T,dite_eq_left h]
  exact (S.divide v h).choose_spec.1

theorem relation (h : v ∈ M) : (y - x) • S.T v = P • (v - S.τ v) := by
  rw [T,dite_eq_left h]
  exact (S.divide v h).choose_spec.2

include S in
theorem cancel (h : (y-x) • v = (y-x) • w) : v = w := by
  funext i
  exact mul_left_cancel₀ S.apart (congrFun h i)

theorem add (hv : v ∈ M) (hw : w ∈ M) : S.T (v+w) = S.T v + S.T w := by
  apply S.cancel
  rw [S.relation (M.add_mem hv hw),smul_add (y-x),S.relation hv,S.relation hw,
    map_add,← smul_add]
  congr 1
  abel

theorem sub (hv : v ∈ M) (hw : w ∈ M) : S.T (v-w) = S.T v - S.T w := by
  apply S.cancel
  rw [S.relation (M.sub_mem hv hw),smul_sub (y-x),S.relation hv,S.relation hw,
    map_sub,← smul_sub]
  congr 1
  abel

theorem zero : S.T 0 = 0 := by
  apply S.cancel
  rw [S.relation (M.zero_mem),map_zero,sub_zero,smul_zero,smul_zero]

theorem mul (hv : v ∈ M) (r : Pol σ K) :
    ∃ t : Pol σ K, S.T (r • v) = S.ρ r • S.T v + t • v := by
  obtain ⟨t,ht⟩ := S.fixed r
  refine ⟨P*t, S.cancel ?_⟩
  rw [S.relation (M.smul_mem r hv), S.semi,smul_add, smul_comm (y-x) (S.ρ r),
    S.relation hv,smul_comm (S.ρ r) P]
  rw [show (y-x) • (P*t) • v = P • (r-S.ρ r) • v by
    rw [ht,smul_smul,smul_smul]; congr 1; ring]
  rw [← smul_add,smul_sub (S.ρ r),sub_smul]
  congr 1
  abel

theorem first (hv : v ∈ M) : S.T (x • v) = y • S.T v - P • v := by
  apply S.cancel
  rw [S.relation (M.smul_mem x hv), S.semi, S.swap, smul_sub (y-x),
    smul_comm (y-x) y, S.relation hv,smul_comm y P,smul_comm (y-x) P,
    ← smul_sub, sub_smul,smul_sub y]
  congr 1
  abel

theorem last (hv : v ∈ (M ⊓ L ⊓ L' : Space σ K V)) : S.T v ∈ (M ⊓ L : Space σ K V) := by
  refine ⟨S.inside hv.1.1, S.sat _ ?_⟩
  rw [S.relation hv.1.1]
  exact L.smul_mem P (L.sub_mem hv.1.2 (S.returns v hv.2))

theorem second (hv : v ∈ (M ⊓ L : Space σ K V)) :
    P • v + x • S.T v ∈ (M ⊓ L ⊓ L' : Space σ K V) := by
  refine ⟨(M ⊓ L).add_mem ((M ⊓ L).smul_mem P hv)
    ⟨M.smul_mem x (S.inside hv.1),S.unlock _ (S.inside hv.1)⟩,?_⟩
  have h := S.relation hv.1
  rw [sub_smul,smul_sub] at h
  rw [show P • v + x • S.T v = P • S.τ v + y • S.T v by
    rw [sub_eq_sub_iff_add_eq_add] at h; rw [← h,add_comm]]
  exact L'.add_mem (L'.smul_mem P (S.sends v hv.2)) (S.unlock' _ (S.inside hv.1))

end Switch

end ModularDefect

end
end CommutingLifts
