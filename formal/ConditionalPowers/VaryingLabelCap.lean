import ConditionalPowers.RealPathWeights
import ConditionalPowers.VaryingStopPaths
import Mathlib.Tactic
noncomputable section
open Finset Real
open scoped Classical
namespace ConditionalPowers.VaryingLabelCap
open RealPathWeights VaryingStopPaths PredictableNetCap
variable {I : ℕ→Type*} [∀ n,Fintype (I n)] {J : Type*} [DecidableEq J]
def flag (par : ∀ n,I (n+1)→I n) (allow : ∀ n,I n→I (n+1)→Bool) :
    ∀ n,I n→Bool
  | 0,_=>true
  | n+1,j=>flag par allow n (par n j) && allow n (par n j) j

/-- On the genuine parent tree the window filter is determined by the
terminal node, rather than assumed as an additional Markov flag. -/
theorem window_cap (p : ∀ n,I n→ℝ) (K : ∀ n,I n→I (n+1)→ℝ)
    (par : ∀ n,I (n+1)→I n) (hp : ∀ n i,0≤p n i) (hk : ∀ n i j,0≤K n i j)
    (hpar : ∀ n i j,K n i j≠0 → par n j=i) (ht : ∑ i,p 0 i≤1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (lab : ∀ n,I n→I (n+1)→J) (wins : ∀ n,I n→Finset J) (N : ℕ) {B : ℝ}
    (hB : 0<B) (hc : ∀ n<N,∀ i,((wins n i).card:ℝ)≤B) (u : ℝ) :
    let q := fun n i y=>∑ j,if lab n i j=y then K n i j else 0
    let info := total par (fun n i j=>-log (q n i (lab n i j)))
    let ok := flag par (fun n i j=>decide (lab n i j∈wins n i))
    (∑ i with ok N i=true ∧ u*(N:ℝ)≤ info N i,p N i)≤exp (-((u-log B)*N)) := by
  classical
  intro q info ok
  let A (n) (i:I n) (j:I (n+1)) : ℝ := if lab n i j∈wins n i then 1 else 0
  let r (n) (i:I n) := if ok n i then p n i else 0
  let z (n) (i:I n) := info n i-n*log B
  have hr (n) (i:I n) : 0≤r n i := by dsimp only [r];split <;> simp [hp]
  have h0 : ∑ i,r 0 i*exp (z 0 i)≤1 := by simpa [r,z,ok,flag,info,total] using ht
  have hrec' (n) (j:I (n+1)) : r (n+1) j=∑ i,r n i*(K n i j*A n i j) := by
    change (if ok (n+1) j then p (n+1) j else 0)=_
    rw [hrec]
    have he : (if ok (n+1) j then ∑ i,p n i*K n i j else 0)=
        ∑ i,if ok (n+1) j then p n i*K n i j else 0 := by cases ok (n+1) j <;> simp
    rw [he]
    apply sum_congr rfl
    intro i _
    by_cases hj:K n i j=0
    · simp [hj]
    · have hF : ok (n+1) j=(ok n i && decide (lab n i j∈wins n i)) := by
        change (ok n (par n j) && decide (lab n (par n j) j∈wins n (par n j)))=_
        rw [hpar n i j hj]
      by_cases e:lab n i j∈wins n i <;> cases e':ok n i <;> simp [hF,r,A,e,e']
  have step (n) (hn:n<N) (i:I n) :
      ∑ j,K n i j*A n i j*exp (z (n+1) j-z n i)≤1 := by
    apply le_trans _ (conditional_label_step (K n i) (A n i) (lab n i) (q n i) (wins n i) (hk n i)
      hB (fun _=>rfl) (hc n hn i) (fun j=>by dsimp [A];split <;> norm_num) (fun j hj=>if_neg hj))
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    by_cases hj:K n i j=0
    · simp [hj]
    · congr 2
      change (info n (par n j)+(-log (q n (par n j) (lab n (par n j) j)))-(n+1:ℕ)*log B)-(info n i-n*log B)=_
      rw [hpar n i j hj]
      push_cast
      ring
  have H := path r z (fun n i j=>K n i j*A n i j) zero_le_one hr h0 hrec' N step
  let S := univ.filter (fun i=>ok N i=true ∧ u*(N:ℝ)≤ info N i)
  have hsubset : ∀ i∈S,(u-log B)*(N:ℝ)≤z N i := by
    intro i hi
    dsimp [z]
    nlinarith only [(mem_filter.mp hi).2.2]
  have HA := ConditionalPowers.filtered_paths (r N) (z N) (hr N) S hsubset H
  have he : ∑ i∈S,r N i=∑ i∈S,p N i := sum_congr rfl fun i hi=>by simp [r,(mem_filter.mp hi).2.1]
  rw [he,one_pow,one_mul] at HA
  exact HA
#print axioms window_cap
end ConditionalPowers.VaryingLabelCap
