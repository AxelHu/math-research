import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Exact finite prefixes of an ordinary independent word law.
Continuation strings still carry their product weights after any
first threshold crossing that was decided from the prefix. -/
noncomputable section
namespace ConditionalPowers.StoppedWordMass
open Finset
variable {A : Type*} [Fintype A]

def wordWeight (p : A→ℝ) {n : ℕ} (w : Fin n→A) : ℝ := ∏ i,p (w i)

theorem wordWeight_one (p : A→ℝ) (h : ∑ i,p i=1) (n : ℕ) :
    ∑ w : Fin n→A,wordWeight p w=1 := by
  unfold wordWeight
  rw [← Fintype.sum_pow, h,one_pow]

omit [Fintype A] in
theorem wordWeight_append (p : A→ℝ) {n m : ℕ} (v : Fin n→A) (w : Fin m→A) :
    wordWeight p (Fin.append v w)=wordWeight p v*wordWeight p w := by
  unfold wordWeight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem prefix_cylinder_mass (p : A→ℝ) (h : ∑ i,p i=1) {n m : ℕ} (v : Fin n→A) :
    ∑ w : Fin m→A,wordWeight p (Fin.append v w)=wordWeight p v := by
  simp_rw [wordWeight_append]
  rw [← Finset.mul_sum,wordWeight_one p h,mul_one]

omit [Fintype A] in
theorem prefix_product_rare (p : A→ℝ) {n : ℕ} (w : Fin n→A)
    {δ : ℝ} (hδ : 0≤δ) (h : ∀ i,δ≤p i) :
    δ^n≤wordWeight p w := by
  unfold wordWeight
  rw [← show (∏ _i : Fin n,δ)=δ^n by simp]
  exact Finset.prod_le_prod (fun _ _=>hδ) (fun i _=>h (w i))

/-- A prefix observes the accumulated duration of the actual letters. -/
def partialDuration (d : A→ℝ) {n : ℕ} (w : Fin n→A) (k : ℕ) : ℝ :=
  ∑ i with i.val<k,d (w i)

omit [Fintype A] in
theorem partial_duration_succ (d : A→ℝ) {n k : ℕ} (w : Fin n→A) (h : k<n) :
    partialDuration d w (k+1)=partialDuration d w k+d (w ⟨k,h⟩) := by
  unfold partialDuration
  have he : (univ.filter (fun i : Fin n=>i.val<k+1)) =
      insert ⟨k,h⟩ (univ.filter (fun i : Fin n=>i.val<k)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [he,Finset.sum_insert]
  · ring
  · simp

omit [Fintype A] in
theorem partial_duration_monotone (d : A→ℝ) (hd : ∀ a,0≤d a) {n : ℕ} (w : Fin n→A) :
    Monotone (partialDuration d w) := by
  intro i j hij
  unfold partialDuration
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hij⟩)
    (fun k _ _=>hd (w k))

omit [Fintype A] in
theorem stopping_index_bounds (d : A→ℝ) {n : ℕ} (w : Fin n→A)
    {T L : ℝ} (hT : 0<T) (hReach : T≤partialDuration d w n)
    (hL : ∀ a,d a≤L) :
    ∃ k : ℕ, 1≤k ∧ k≤n ∧ T≤partialDuration d w k ∧ partialDuration d w k<T+L ∧
      ∀ j<k,partialDuration d w j<T := by
  classical
  have ex : ∃ q,T≤partialDuration d w q := ⟨n,hReach⟩
  let k := Nat.find ex
  have hk : T≤partialDuration d w k := Nat.find_spec ex
  have hkn : k≤n := Nat.find_min' ex hReach
  have hk0 : 0<k := by
    by_contra! h
    have e : k=0 := by omega
    rw [e] at hk
    simp [partialDuration] at hk
    linarith
  have hd (j : ℕ) (hj : j<k) : partialDuration d w j<T :=
    lt_of_not_ge (Nat.find_min ex hj)
  have hK : k-1<n := by omega
  have H := partial_duration_succ d w hK
  have he : k-1+1=k := by omega
  rw [he] at H
  refine ⟨k,hk0,hkn,hk,?_,hd⟩
  linarith only [H,hd (k-1) (by omega),hL (w ⟨k-1,hK⟩)]

end ConditionalPowers.StoppedWordMass
