module
public import CommutingLifts.ModularDefectCancellation
public import CommutingLifts.ModularDefectGlobal
public import CommutingLifts.CumulantsEnumerate

/-!
# Multivariate descent markings and the alternating inventory sum
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


variable {R : Type*} [CommRing R] (z : Fin n × Fin n → R)

def chosen (w : Fin n → Fin m) (e : Fin n × Fin n) : Prop :=
  e.1.val+1 = e.2.val ∧ w e.2 < w e.1

def marking (w : Fin n → Fin m) : R :=
  ∏ e, if chosen w e then z e else 1

def difference (S : Finset (Fin n × Fin n)) :=
  ∏ e ∈ S, (z e - 1)

theorem marked_expansion (w : Fin n → Fin m) :
    marking z w = ∑ S, if Forced S w then difference z S else 0 := by
  let f := fun e => if chosen w e then z e - 1 else 0
  have he : marking z w = ∏ e, (1 + f e) := by
    apply prod_congr rfl
    intro e _
    unfold f
    split <;> ring
  rw [he, prod_one_add,powerset_univ]
  apply sum_congr rfl
  intro S _
  by_cases h : Forced S w
  · rw [ite_eq_left h,difference]
    exact prod_congr rfl fun e he => ite_eq_left (show chosen w e from h e he)
  rw [ite_eq_right h]
  change ¬∀ e ∈ S, chosen w e at h
  push Not at h
  obtain ⟨e,he,hn⟩ := h
  exact prod_eq_zero he (ite_eq_right hn)

variable (lam : Fin m → ℕ)

theorem shifted_sum (f : (Fin n → Fin m) → R) (σ : Perm (Fin m)) :
    readout lam (collect f) σ = ∑ w, if Fits lam σ (freq w) then f w else 0 := by
  rw [readout]
  split
  · rename_i h
    symm
    refine Eq.trans ?_ (fiber_sum f (fun w => Fits lam σ (freq w)) (Classical.choice h).val ?_)
    · exact sum_congr (univ_eq _ _) (fun _ _ => rfl)
    intro v
    have e := (Classical.choice h).property
    refine ⟨fun k => funext (fun i => Nat.add_right_cancel ((k i).trans (e i).symm)),?_⟩
    intro k
    rw [k]
    exact e
  · rename_i h
    exact (sum_eq_zero fun w _ => ite_eq_right (fun hw => h ⟨⟨w,hw⟩⟩)).symm

theorem signed_sum (f : (Fin n → Fin m) → R) :
    extract lam (collect f) =
      ∑ p : Input m n, if Fits lam p.1 (freq p.2) then sign p.1 • f p.2 else 0 := by
  rw [extract,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro σ _
  rw [shifted_sum,smul_sum]
  apply sum_congr rfl
  intro w _
  simp only
  split <;> simp

end Tableau

end ModularDefect

end
end CommutingLifts
