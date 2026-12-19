import ConditionalPowers.NormalizedWordOperator
import ConditionalPowers.CompactSourceCap
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric Real
open scoped Classical
namespace ConditionalPowers.CompactFrameProducts
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct RealStopTree RealStopGeometry NormalizedWordOperator
variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def compose (D:Set (Z→L[ℝ] Y)) (C:Set (Z→L[ℝ] Z)) : Set (Z→L[ℝ] Y) :=
  (fun z:(Z→L[ℝ] Y)×(Z→L[ℝ] Z)=>z.1.comp z.2) '' (D×ˢC)
theorem compact (D:Set (Z→L[ℝ] Y)) (C:Set (Z→L[ℝ] Z)) (hD:IsCompact D) (hC:IsCompact C) :
    IsCompact (compose D C) := by
  apply (hD.prod hC).image
  fun_prop
theorem mem {D:Set (Z→L[ℝ] Y)} {C:Set (Z→L[ℝ] Z)} {P:Z→L[ℝ] Y} {F:Z→L[ℝ] Z}
    (hp:P∈D) (hF:F∈C) : P.comp F∈compose D C := ⟨(P,F),⟨hp,hF⟩,rfl⟩
theorem test (dim:(Z→L[ℝ] Y)→ℝ) (D:Set (Z→L[ℝ] Y)) (C:Set (Z→L[ℝ] Z)) {s:ℝ}
    (hD:∀ P∈D,s<dim P) (hinv:∀ (P:Z→L[ℝ] Y) F,F∈C → dim (P.comp F)=dim P) :
    ∀ Q∈compose D C,s<dim Q := by
  rintro _ ⟨⟨P,F⟩,⟨hp,hF⟩,rfl⟩
  change s<dim (P.comp F)
  rw [hinv _ _ hF]
  exact hD _ hp

variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] in
/-- Positivity of a genuine word gives a realizing address, so its
normalized affine frame belongs to the same compact closure as past
frames. No restriction is demanded of syntactically possible pad words. -/
theorem live (μ:Measure (Addr A)) (L:∀ i,A i→T i→L[ℝ] T i) (d:∀ i,A i→ℝ) (pad:∀ i,A i)
    (m:ℝ) (hm:1≤m) (N:ℕ→I→ℕ) (hN:∀ n i x,log (m^n)≤elapsed (d i) x (N n i))
    (n:ℕ) :
    let W:=fun j=>read d (fun _=>log (m^j)) (N j) (hN j) pad
    ∀ w:Live μ W n, op L (m^n) (N n) pad w.val ∈ closure (frames L d pad) := by
  intro W w
  have hn : (W n ⁻¹' {w.val}).Nonempty := by
    by_contra h
    have he : W n ⁻¹' {w.val}=∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hp:=w.2
    simp only [weight,he,measureReal_empty,lt_self_iff_false] at hp
  obtain ⟨z,hz⟩:=hn
  exact subset_closure ⟨m^n,one_le_pow₀ hm,N n,hN n,z,congrArg (op L (m^n) (N n) pad) hz.symm⟩
#print axioms compact
#print axioms live
end ConditionalPowers.CompactFrameProducts
