import ConditionalPowers.StoppedFrameBounds
import ConditionalPowers.FixedFreshAtoms
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
namespace ConditionalPowers.RealStopGeometry
open OrdinaryStop TransferStops BernoulliPrepend ClockFrames ClockComposition StoppedAffineProduct StoppedFrameBounds
variable {I : Type*} [Fintype I] {A T : I→Type*}
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
abbrev eval (code : ∀ i,(ℕ→A i)→T i) (x : Addr A) := fun i=>code i (x i)

omit [Fintype I] in
theorem prepend_read (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ) (hN : ∀ i x,s i≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (z x : Addr A) :
    let W := read d s N hN pad
    let k := fun i=>(W z i).1.val
    W (prepend k z x)=W z := by
  intro W k
  funext i
  apply (Iff.of_eq (congrArg ((prepend k z x i)∈·) (stop_fiber (d i) (s i) (N i) (hN i) (pad i) (z i)))).mpr
  intro j
  have h : (j:ℕ)<k i := j.isLt
  simp only [prepend,if_pos h]

omit [Fintype I] in
theorem split (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i)
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ) (hN : ∀ i x,s i≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (z : Addr A) (M : ℝ) (hm : M≠0) :
    let W := read d s N hN pad
    let k := fun i=>(W z i).1.val
    eval code z=shift L b N pad (W z)+M⁻¹ • frame L M N pad (W z) (eval code (fun i=>drop (z i) (k i))) := by
  intro W k
  funext i
  have hf (x:ℕ→A i) : code i x=b i (x 0)+L i (x 0) (code i (drop x 1)) := by
    have he : drop x 1=(fun j=>x (j+1)) := funext fun j=>by simp [ClockComposition.drop,Nat.add_comm]
    rw [he];exact rec i x
  have h := affine_prefix_decomposition (L i) (b i) (code i) hf (k i) (z i)
  have hg : ∀ n<k i,complete N pad (W z) i n=z i n :=
    realized_word_agrees (d i) (s i) (N i) (hN i) (pad i) (z i)
  obtain ⟨hl,ht⟩ := affine_data_eq_of_prefix (L i) (b i) (k i) _ _ hg
  change code i (z i) = wordTranslation (L i) (b i) (k i) (complete N pad (W z) i) +
    M⁻¹ • (M • wordLinear (L i) (k i) (complete N pad (W z) i) (code i (drop (z i) (k i))))
  rw [smul_smul,inv_mul_cancel₀ hm,one_smul,hl,ht]
  exact h

omit [Fintype I] in
theorem prepended (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i)
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ) (hN : ∀ i x,s i≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (z x : Addr A) (M : ℝ) (hm : M≠0) :
    let W := read d s N hN pad
    let k := fun i=>(W z i).1.val
    eval code (prepend k z x)=shift L b N pad (W z)+M⁻¹ • frame L M N pad (W z) (eval code x) := by
  intro W k
  have H := split L b code rec d s N hN pad (prepend k z x) M hm
  change eval code (prepend k z x)=shift L b N pad (W (prepend k z x))+M⁻¹ • frame L M N pad
    (W (prepend k z x)) (eval code (fun i=>drop (prepend k z x i) ((W (prepend k z x) i).1.val))) at H
  have he : W (prepend k z x)=W z := prepend_read d s N hN pad z x
  rw [he] at H
  have eq : (fun i=>drop (prepend k z x i) ((W z i).1.val))=x := by
    funext i n
    change (if k i+n<k i then _ else x i (k i+n-k i))=x i n
    simp
  rwa [eq] at H

theorem distance (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i)
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    (M : ℝ) (hm : 0<M) (N : I→ℕ) (hN : ∀ i x,Real.log M≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (R : ℝ) (hr : ∀ z,‖eval code z‖≤R) (z : Addr A) :
    let W := read d (fun _=>Real.log M) N hN pad
    ‖eval code z-shift L b N pad (W z)‖≤M⁻¹*R := by
  intro W
  let y := fun i=>drop (z i) ((W z i).1.val)
  have h : eval code z=shift L b N pad (W z)+M⁻¹ • frame L M N pad (W z) (eval code y) :=
    split L b code rec d _ N hN pad z M hm.ne'
  rw [h,add_sub_cancel_left,norm_smul_of_nonneg (inv_nonneg.mpr hm.le)]
  exact mul_le_mul_of_nonneg_left ((contracting L d hL M hm N hN pad z (eval code y)).trans (hr y)) (inv_nonneg.mpr hm.le)
#print axioms prepended
#print axioms distance
end ConditionalPowers.RealStopGeometry
