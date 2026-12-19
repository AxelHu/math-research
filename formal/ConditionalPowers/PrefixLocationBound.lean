import ConditionalPowers.StoppedFrameBounds
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
namespace ConditionalPowers.PrefixLocationBound
open StoppedAffineProduct StoppedFrameBounds PrefixSimilarity BernoulliPrepend PhysicalSimilarityCriterion
  TransferStops ClockFrames ClockComposition OrdinaryStop
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]

private theorem affine_eval {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : A→V→L[ℝ] V) (b : A→V) (n : ℕ) (z : ℕ→A) (x : V) :
    iterate (fun a y=>b a+L a y) n z x = wordTranslation L b n z+wordLinear L n z x := by
  induction n generalizing z with
  | zero => simp [iterate,wordTranslation,wordLinear]
  | succ n ih =>
    have he : (fun j=>z (j+1))=drop z 1 := funext fun j=>by simp [drop,Nat.add_comm]
    simp only [iterate,Function.comp_apply,ih,he,wordTranslation,wordLinear,ContinuousLinearMap.comp_apply,map_add,add_assoc]

omit [DecidableEq I] in
theorem location (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i)
    (rec : ∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    (M : ℝ) (hM : 1≤M) (N : I→ℕ) (hN : ∀ i x,Real.log M≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (R : ℝ) (hR : ∀ a : Addr A, ‖fun i=>code i (a i)‖≤R)
    (z : Addr A) :
    let W := read d (fun _=>Real.log M) N hN pad
    ‖shift L b N pad (W z)‖≤2*R := by
  intro W
  let w := W z
  let t := fun i=>(w i).1.val
  let p := complete N pad w
  let E := fun (a : Addr A) i=>code i (a i)
  let a : Addr A := fun i _=>pad i
  let y := E (prepend t p a)
  have hMp : 0<M := by linarith
  have he : y=shift L b N pad w+M⁻¹ • frame L M N pad w (E a) := by
    funext i
    rw [show y i=iterate (fun e x=>b i e+L i e x) (t i) (p i) (E a i) from
      code_prefix (fun e x=>b i e+L i e x) (code i) (rec i) (t i) (p i) (a i),affine_eval]
    simp [t,p,E,shift,frame,smul_smul,hMp.ne']
  have hn : ‖M⁻¹ • frame L M N pad w (E a)‖ ≤ R := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hMp.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hMp).mpr hM)).trans
      ((contracting L d hL M hMp N hN pad z (E a)).trans (hR a))
  have hb : shift L b N pad w=y-M⁻¹ • frame L M N pad w (E a) := by rw [he,add_sub_cancel_right]
  rw [show W z=w from rfl,hb]
  exact (norm_sub_le _ _).trans (by linarith only [hR (prepend t p a),show ‖y‖≤R from hR _,hn])

#print axioms location
end ConditionalPowers.PrefixLocationBound
