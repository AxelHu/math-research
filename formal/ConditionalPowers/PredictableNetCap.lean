import ConditionalPowers.Histories
import TangentBands.Restriction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Turning label information into a simultaneous mass cap. A small
set of labels is allowed after fixing the actual past; its probabilities
cancel before summing the possible children. -/
noncomputable section
namespace ConditionalPowers.PredictableNetCap
open Real Finset
variable {I J : Type*} [Fintype I] [DecidableEq J]

theorem conditional_label_step (K A : I→ℝ) (label : I→J) (q : J→ℝ)
    (L : Finset J) {B : ℝ} (hK : ∀ i,0≤K i) (hB : 0<B)
    (hq : ∀ j, (∑ i, if label i=j then K i else 0)=q j)
    (hL : (L.card:ℝ)≤B)
    (hA : ∀ i,A i≤1) (hOut : ∀ i,label i∉L → A i=0) :
    (∑ i,K i*A i*exp (-log (q (label i))-log B))≤1 := by
  have H := TangentBands.cancel_label K label q L A B hK hB hq hL hA hOut
  refine le_trans ?_ H
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : K i=0
  · simp [h]
  · have hQi : 0<q (label i) := by
      have hKi : 0<K i := (hK i).lt_of_ne' h
      rw [← hq]
      have hi := Finset.single_le_sum
        (s:=Finset.univ) (f:=fun k=>if label k=label i then K k else 0)
        (fun k _=>by by_cases e : label k=label i <;> simp [e,hK])
        (Finset.mem_univ i)
      simp only [if_true] at hi
      exact hKi.trans_le hi
    rw [show -log (q (label i))-log B= -(log (B*q (label i))) by
      rw [log_mul hB.ne' hQi.ne']; ring, exp_neg,exp_log (mul_pos hB hQi),div_eq_mul_inv]

theorem predictable_low_mass_cap (p z : ℕ→I→ℝ) (K A : ℕ→I→I→ℝ)
    (label : ℕ→I→I→J) (q : ℕ→I→J→ℝ) (L : ℕ→I→Finset J) {B : ℝ}
    (hB : 0<B) (hp : ∀ n i,0≤p n i) (hK : ∀ n i j,0≤K n i j)
    (hq : ∀ n i j, (∑ k,if label n i k=j then K n i k else 0)=q n i j)
    (hL : ∀ n i,((L n i).card:ℝ)≤B)
    (hA : ∀ n i j,A n i j≤1) (hOut : ∀ n i j,label n i j∉L n i → A n i j=0)
    (h0 : ∑ i,p 0 i*exp (z 0 i)≤1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*(K n i j*A n i j))
    (hinc : ∀ n i j,K n i j*A n i j≠0 →
         z (n+1) j-z n i= -log (q n i (label n i j))-log B)
    (n : ℕ) (u : ℝ) :
    (∑ i with u≤z n i,p n i)≤exp (-u) := by
  have hStep (k : ℕ) (i : I) :
      (∑ j,(K k i j*A k i j)*exp (z (k+1) j-z k i))≤1 := by
    refine le_trans ?_ (conditional_label_step (K k i) (A k i) (label k i) (q k i) (L k i)
      (hK k i) hB (hq k i) (hL k i) (hA k i) (hOut k i))
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : K k i j*A k i j=0
    · rw [hj,zero_mul,zero_mul]
    · rw [hinc k i j hj]
  have H := ConditionalPowers.path_information p z (fun n i j=>K n i j*A n i j)
    zero_le_one hp h0 hrec hStep n
  simpa only [one_pow,one_mul] using
    ConditionalPowers.filtered_paths (p n) (z n) (hp n) (univ.filter (fun i=>u≤z n i))
      (fun i hi=>(Finset.mem_filter.mp hi).2) H

end ConditionalPowers.PredictableNetCap
