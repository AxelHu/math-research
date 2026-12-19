import QuadraticRank.Shortlist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic

/-! Recover the budget profile directly from a finite collection of
weights. No ordering or rationality hypothesis on the weights is needed. -/
open Finset
noncomputable section
namespace QuadraticRank.Source

variable {I : Type*} [Fintype I] (α : I → ℝ)

def eligible (c : ℤ) : Finset (Finset I) :=
  univ.powerset.filter fun T => ∑ i ∈ T, α i ≤ max (c : ℝ) 0

lemma exists_maximizer (c : ℤ) :
    ∃ T ∈ eligible α c, ∀ S ∈ eligible α c, S.card ≤ T.card := by
  have h : ∅ ∈ eligible α c := by simp [eligible]
  exact Finset.exists_max_image _ Finset.card ⟨_,h⟩

def best (c : ℤ) : Finset I := Classical.choose (exists_maximizer α c)

def capacity (c : ℤ) : ℤ := (best α c).card

theorem feasible {c : ℤ} (hc : 0 ≤ c) : ∑ i ∈ best α c, α i ≤ c := by
  have h := (Finset.mem_filter.mp (Classical.choose_spec (exists_maximizer α c)).1).2
  exact h.trans_eq (max_eq_left (by exact_mod_cast hc))

theorem capacity_upper {c : ℤ} (S : Finset I) (hs : ∑ i ∈ S, α i ≤ c) :
    (S.card : ℤ) ≤ capacity α c := by
  have h : S ∈ eligible α c := Finset.mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _), hs.trans (le_max_left _ _)⟩
  unfold capacity best
  exact_mod_cast (Classical.choose_spec (exists_maximizer α c)).2 S h

variable {k : ℤ} (mass : (k : ℝ) < ∑ i, α i) (small : ∀ i, α i ≤ 1)

include mass in
theorem gap {c : ℤ} (hc : 0 ≤ c) (hk : c ≤ k) :
    capacity α c < (Fintype.card I : ℤ) := by
  have hne : best α c ≠ univ := by
    intro h
    have hm := feasible α hc
    rw [h] at hm
    exact mass.not_ge (hm.trans (by exact_mod_cast hk))
  unfold capacity
  have h := Finset.card_lt_card (show best α c ⊂ (univ : Finset I) from
    (lt_of_le_of_ne (subset_univ _) hne))
  rw [card_univ] at h
  exact_mod_cast h

include mass small in
theorem step {c : ℤ} (hc : 0 ≤ c) (hk : c < k) :
    capacity α c + 1 ≤ capacity α (c+1) := by
  classical
  have hcard : (best α c).card < (univ : Finset I).card := by
    rw [card_univ]
    have h := gap α mass hc hk.le
    unfold capacity at h
    exact_mod_cast h
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hcard
  have h : ∑ i ∈ insert a (best α c), α i ≤ ((c+1 : ℤ) : ℝ) := by
    rw [sum_insert ha, Int.cast_add, Int.cast_one]
    linarith only [small a, feasible α hc]
  have hle := capacity_upper α _ h
  rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one] at hle
  exact hle

include mass small in
theorem grow {c d : ℤ} (hc : 0 ≤ c) (h : c ≤ d) (hk : d ≤ k) :
    capacity α c + (d-c) ≤ capacity α d := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d = c+n := ⟨(d-c).toNat,by omega⟩
  subst d
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := step α mass small (c:=c+n) (by omega) (by omega)
    have hprev := ih (by omega) (by omega)
    rw [Nat.cast_succ, ← add_assoc]
    omega

def profile (hk : 1 ≤ k) (mass : (k : ℝ) < ∑ i, α i) (small : ∀ i, α i ≤ 1) : Profile where
  k := k
  r := Fintype.card I
  j := capacity α
  hk := hk
  lower c _h hk' := by
    have h := grow α mass small (c:=0) le_rfl (d:=c) (by omega) hk'
    have h₀ : 0 ≤ capacity α 0 := Int.natCast_nonneg _
    omega
  grow c d hc hcd hd := grow α mass small (c:=c) (d:=d) (by omega) hcd hd
  gap := gap α mass (by omega) le_rfl

end QuadraticRank.Source
