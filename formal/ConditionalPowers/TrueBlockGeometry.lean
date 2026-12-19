import ConditionalPowers.RealStopGeometry
import ConditionalPowers.BlockGridGeometry
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory
namespace ConditionalPowers.TrueBlockGeometry
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct RealStopGeometry
variable {I : Type*} [Fintype I] {A T : I→Type*}
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The geometrical comparison in the block-entropy argument for the
actual consecutive stops. Normalize the difference of whole translations
instead of postulating independent identically sized symbolic blocks.
After scaling to label units, the error is bounded independently of both
absolute time and block length. -/
theorem compare (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i)
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    (M m : ℝ) (hM : 0<M) (hm : 0<m) (N K : I→ℕ) (hN : ∀ i x,Real.log M≤elapsed (d i) x (N i))
    (hK : ∀ i x,Real.log (M*m)≤elapsed (d i) x (K i))
    (pad : ∀ i,A i) (R : ℝ) (hr : ∀ z,‖eval code z‖≤R) (Q : (∀ i,T i)→L[ℝ]V) (z x : Addr A) :
    let i := read d (fun _=>Real.log M) N hN pad z
    let u := prepend (fun j=>(i j).1.val) z x
    let j := read d (fun _=>Real.log (M*m)) K hK pad u
    let v := m • Q (frame L M N pad i (eval code x))
    let child := (M*m) • Q (shift L b K pad j-shift L b N pad i)
    ‖v-child‖≤‖Q‖*R ∧ ‖child‖≤(m+1)*(‖Q‖*R) := by
  intro i u j v child
  have hsplit : eval code u=shift L b N pad i+M⁻¹ • frame L M N pad i (eval code x) :=
    prepended L b code rec d _ N hN pad z x M hM.ne'
  have hdist : ‖eval code u-shift L b K pad j‖≤(M*m)⁻¹*R :=
    distance L b code rec d hL (M*m) (mul_pos hM hm) K hK pad R hr u
  have he : v=(M*m) • Q (eval code u-shift L b N pad i) := by
    rw [hsplit,add_sub_cancel_left,map_smul,smul_smul]
    change m • _=(M*m*M⁻¹) • _
    rw [show M*m*M⁻¹=m by field_simp]
  have he' : v-child=(M*m) • Q (eval code u-shift L b K pad j) := by
    rw [he]
    change (M*m) • Q (eval code u-shift L b N pad i)-(M*m) • Q (shift L b K pad j-shift L b N pad i)=_
    rw [←smul_sub,←map_sub,sub_sub_sub_cancel_right]
  have hdiff : ‖v-child‖≤‖Q‖*R := by
    rw [he',norm_smul_of_nonneg (mul_pos hM hm).le]
    refine (mul_le_mul_of_nonneg_left ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist Q.opNorm_nonneg)) (mul_pos hM hm).le).trans_eq ?_
    field_simp
  have hv : ‖v‖≤m*(‖Q‖*R) := by
    change ‖m • _‖≤_
    rw [norm_smul_of_nonneg hm.le]
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((StoppedFrameBounds.contracting L d hL M hM N hN pad z _).trans (hr x)) Q.opNorm_nonneg)
  refine ⟨hdiff,?_⟩
  have a := norm_add_le (child-v) v
  rw [sub_add_cancel,norm_sub_rev] at a
  linarith
#print axioms compare
end ConditionalPowers.TrueBlockGeometry
