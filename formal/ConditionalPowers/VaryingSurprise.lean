import ConditionalPowers.VaryingLabelCap
import Mathlib.Tactic
noncomputable section
open Finset Real
open scoped Classical
namespace ConditionalPowers.VaryingSurprise
open RealPathWeights VaryingStopPaths
variable {I : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,MeasurableSpace (I n)]
  [∀ n,MeasurableSingletonClass (I n)] {J : Type*} [DecidableEq J]

/-- For each net point, compute its predictable entropies from the
actual conditional row. We need a lower bound for the one-step entropy
only before the last full block, and bounded surprise deviations only
on genuine transitions. -/
theorem low (p : ∀ n,I n→ℝ) (K : ∀ n,I n→I (n+1)→ℝ)
    (par : ∀ n,I (n+1)→I n) (hp : ∀ n i,0≤p n i) (hk : ∀ n i j,0≤K n i j)
    (hpar : ∀ n i j,K n i j≠0 → par n j=i) (ht : ∑ i,p 0 i≤1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hK1 : ∀ n i,∑ j,K n i j=1) (lab : ∀ n,I n→I (n+1)→J) (N : ℕ)
    {u δ D : ℝ} (hδ : 0≤δ) (hD : 0<D) :
    let q := fun n i y=>∑ j,if lab n i j=y then K n i j else 0
    let L := fun n i j=>-log (q n i (lab n i j))
    let m := fun n i=>∑ j,K n i j*L n i j
    let info := total par L
    (∀ n<N,∀ i,u+δ≤m n i) →
    (∀ n<N,∀ i j,K n i j≠0 → |m n i-L n i j|≤D) →
    (∑ i with info N i≤u*N,p N i)≤exp (-(δ^2/(2*D^2))*N) := by
  classical
  intro q L m info hmean hdev
  let av := total par (fun n i _=>m n i)
  let z (n) (i:I n) := av n i-info n i
  have hz0 (i:I 0) : z 0 i=0 := by simp [z,av,info,total]
  have hi (n) (_:n<N) (i:I n) (j:I (n+1)) (he:K n i j≠0) :
      z (n+1) j-z n i=m n i-L n i j := by
    change (av n (par n j)+m n (par n j)-(info n (par n j)+L n (par n j) j))-(av n i-info n i)=_
    rw [hpar n i j he]
    ring
  have hm (n) (_:n<N) (i:I n) : ∑ j,K n i j*(m n i-L n i j)=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hK1,one_mul]
    exact sub_self _
  have H := centered p z K (fun n i j=>m n i-L n i j) hp hk hK1 hrec ht hz0 N hi hm hD hδ hdev
  have ha (n) (hn:n≤N) (i:I n) : (u+δ)*n≤av n i := by
    induction n with
    | zero => simp [av,total]
    | succ n ih =>
      change (u+δ)*(n+1:ℕ)≤av n (par n i)+m n (par n i)
      push_cast
      rw [mul_add,mul_one]
      exact add_le_add (ih (by omega) _) (hmean n (by omega) _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>hp N i)).trans H
  intro i hi'
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  dsimp [z]
  nlinarith only [ha N le_rfl i,(mem_filter.mp hi').2]
#print axioms low
end ConditionalPowers.VaryingSurprise
