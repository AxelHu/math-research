import PeakFlat.ScaledSimilarityClosure
import PeakFlat.ActualStoppedIteration
import Mathlib.Tactic

/-! A concrete prefix-stable class for the paper: every slot is a
scaled isometry of ratio in [a,1], and each copy has the same
normalized spatial projection blocks. -/
noncomputable section
namespace PeakFlat.NormalizedSimilarityFamily
open MeasureTheory Set Metric Finset ActualStoppedIteration
open ActualStoppedLaw FirstStoppedMixture ScaledSimilarityClosure
open scoped ENNReal

variable {V W I : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

structure RatioMap (a : ℝ) where
  linear : V→L[ℝ] V
  scale : ℝ
  scale_mem : scale ∈ Icc a 1
  has_ratio : adjointRatio linear scale

abbrev index (m : ℕ) := Σ _ : Fin m,I

abbrev Family (a : ℝ) (m : ℕ) := (index (I:=I) m)→RatioMap (V:=V) a

def block (B : I→V→L[ℝ] W) (m : ℕ) (i : I) : V→L[ℝ] W :=
  (Real.sqrt (m:ℝ))⁻¹ • B i

def array (B : I→V→L[ℝ] W) {a : ℝ} {m : ℕ} (X : Family (V:=V) (I:=I) a m)
    (j : index (I:=I) m) : V→L[ℝ] W :=
  (block B m j.2).comp (X j).linear

theorem array_adjoint_norm (B : I→V→L[ℝ] W) {a : ℝ} {m : ℕ}
    (X : Family (V:=V) (I:=I) a m) (j : index (I:=I) m) (y : W) :
    ‖(array B X j).adjoint y‖=((X j).scale/Real.sqrt (m:ℝ))*‖(B j.2).adjoint y‖ := by
  rw [array,factored_adjoint_norm _ (X j).has_ratio,block,map_smul,
    ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  ring

theorem array_slot_norm_upper (B : I→V→L[ℝ] W) {a : ℝ} (ha : 0≤a) {m : ℕ}
    (X : Family (V:=V) (I:=I) a m) (j : index (I:=I) m) :
    ‖array B X j‖≤‖B j.2‖/Real.sqrt (m:ℝ) := by
  rw [←(ContinuousLinearMap.adjoint.norm_map (array B X j))]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y=>?_ )
  rw [array_adjoint_norm]
  have hs : 0≤(X j).scale := ha.trans (X j).scale_mem.1
  have hB := (B j.2).adjoint.le_opNorm y
  rw [ContinuousLinearMap.adjoint.norm_map] at hB
  calc
    _ ≤ (1/Real.sqrt (m:ℝ))*(‖B j.2‖*‖y‖) :=
      mul_le_mul (div_le_div_of_nonneg_right (X j).scale_mem.2 (by positivity))
        hB (norm_nonneg _) (by positivity)
    _ = _ := by ring

omit [CompleteSpace W] in
theorem family_prefix_stable {M : ℕ}
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hA : ∀ j,adjointRatio (A j) (r j))
    {a β ρ : ℝ} (ha : 0<a) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    (hρ : 0<ρ) (hρ₁ : ρ≤1) (B : I→V→L[ℝ] W) (m : ℕ) :
    ∃ N : ℕ,∃ nextX : ∀ X : Family (V:=V) (I:=I) a m,
      (∀ i,choices p A w r (array B) (fun X i=>(X i).scale) N ρ X i)→Family (V:=V) (I:=I) a m,
      ∀ X f i,array B (nextX X f) i =
        prefixChild p A w r (array B) (fun X i=>(X i).scale) N ρ X f i := by
  obtain ⟨N,hN⟩ := exists_uniform_stopping_depth hβ hβ₁ hρ (U:=1)
  let initial := fun (X : Family (V:=V) (I:=I) a m) i=>(X i).scale
  let rows := ActualStoppedIteration.rows p A w r (array B) initial N ρ
  let J (X : Family (V:=V) (I:=I) a m) i := Fin ((rows X i).length)
  have hExists (X : Family (V:=V) (I:=I) a m) (i : index (I:=I) m) (j : J X i) :
      ∃ C : V→L[ℝ] V,∃ τ∈Icc a 1,
        ρ⁻¹ • ((rows X i).get j).2.linear=(block B m i.2).comp C ∧ adjointRatio C τ :=
    prefixRows_child_stays_in_ratio_interval p A w r hA
      (fun i=>block B m i.2) (array B X) (initial X) ha hβ hLo hHi N hρ
      (fun i=>⟨(X i).linear,rfl,(X i).has_ratio⟩)
      (fun i=>(mul_le_of_le_one_right ha.le hρ₁).trans (X i).scale_mem.1)
      (fun i=>hN _ (X i).scale_mem.2) i j
  choose C τ hτ hF hRatio using hExists
  exact ⟨N,fun X f i=>⟨C X i (f i),τ X i (f i),hτ X i (f i),hRatio X i (f i)⟩,
    fun X f i=>(hF X i (f i)).symm⟩

#print axioms family_prefix_stable
end PeakFlat.NormalizedSimilarityFamily
