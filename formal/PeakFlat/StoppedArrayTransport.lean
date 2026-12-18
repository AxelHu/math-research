import PeakFlat.ArrayFiniteMixture
import PeakFlat.ActualStoppedLaw
import Mathlib.Tactic

/-! Actual first-stopped arrays, with separate first cuts in each independent
copy. The resulting common dilation is exact at the level of actual laws. -/
noncomputable section
namespace PeakFlat.StoppedArrayTransport
open MeasureTheory Measure Set Finset Module
open ActualFourierLaw ActualArray SignedFourierTransport
  AffineWindowLaw FirstStoppedMixture ActualStoppedLaw ArrayFiniteMixture
open scoped ENNReal
set_option maxHeartbeats 1250000
variable {V W I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
local instance : DecidableEq I := Classical.decEq I

theorem stoppedLeaves_weight_ne_top {S : Type*} (stop : S→Bool)
    (p : S→List (ℝ≥0∞×S)) (h : ∀ s q,q∈p s→q.1≠⊤) :
    ∀ n s u,u∈stoppedLeaves stop p n s →u.1≠⊤ := by
  intro n
  induction n with
  | zero => intro s u hu; simp [stoppedLeaves] at hu; subst u; simp
  | succ n ih =>
    intro s u hu
    cases hs : stop s with
    | true =>
      simp [stoppedLeaves,hs] at hu
      subst u
      simp
    | false =>
      simp only [stoppedLeaves,hs,Bool.false_eq_true,if_false,List.mem_flatMap,List.mem_map] at hu
      obtain ⟨q,hq,r,hr,rfl⟩ := hu
      exact ENNReal.mul_ne_top (h s q hq) (ih _ _ hr)

def prefixRows {M : ℕ} (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V)
    (r : Fin M→ℝ) (L : I→V→L[ℝ] W) (initial : I→ℝ) (N : ℕ) (ρ : ℝ) (i : I) :=
  stoppedLeaves (fun s : AffineState V W=>decide (s.scale≤ρ)) (branch p A w r) N
    (⟨L i,0,initial i⟩ : AffineState V W)

omit [Fintype I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem prefixRows_weight_ne_top {M : ℕ} (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V)
    (r : Fin M→ℝ) (L : I→V→L[ℝ] W) (initial : I→ℝ) (N : ℕ) (ρ : ℝ) (i : I)
    (hp : ∀ j,p j≠⊤) (z : ℝ≥0∞×AffineState V W) (hz : z∈prefixRows p A w r L initial N ρ i) :
    z.1≠⊤ := by
  refine stoppedLeaves_weight_ne_top _ (branch p A w r) (fun s q hq=>?_ ) N _ _ hz
  obtain ⟨j,rfl⟩ : ∃ j : Fin M,(p j,next s (A j) (w j) (r j))=q := List.mem_ofFn.mp hq
  exact hp j

theorem exact_band_transport_of_first_stopped_arrays {M : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    (L : I→V→L[ℝ] W) (initial : I→ℝ) (N : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    (χ : W→ℂ) (hχ : Integrable χ) (y : W) :
    let rows := prefixRows p A w r L initial N ρ
    let J (i : I) := Fin (rows i).length
    let weight (i : I) (j : J i) := ((rows i).get j).1.toReal
    let child (i : I) (j : J i) := ρ⁻¹ • ((rows i).get j).2.linear
    let shift (i : I) (j : J i) := ((rows i).get j).2.offset
    (ρ^finrank ℝ W)⁻¹ •
      (∑ f : (∀ i,J i),(((∏ i,weight i (f i)) : ℝ):ℂ)*
        band χ (arrayLaw ν (fun i=>child i (f i))) (ρ⁻¹ • (y-∑ i,shift i (f i)))) =
      band (fun ξ=>χ (ρ • ξ)) (arrayLaw ν L) y := by
  dsimp only
  let rows := prefixRows p A w r L initial N ρ
  let J (i : I) := Fin (rows i).length
  let q (i : I) (j : J i) := (rows i).get j
  let p' (i : I) (j : J i) := (q i j).1.toReal
  let C (i : I) (j : J i) := ρ⁻¹ • (q i j).2.linear
  let D (i : I) (j : J i) := (q i j).2.offset
  have hParts (i : I) :
      ν.map (L i)=∑ j : J i,ENNReal.ofReal (p' i j) • scaleTranslate (ν.map (C i j)) ρ (D i j) := by
    have hMix := actual_first_stopped_mixture ν p A w r hν (fun s=>decide (s.scale≤ρ))
      (⟨L i,0,initial i⟩ : AffineState V W) N
    have hList : ((rows i).map (fun q=>q.1 • ν.map (eval q.2))).sum=ν.map (L i) := by
      have hzero : eval (⟨L i,0,initial i⟩ : AffineState V W)=L i := by
        funext x
        simp [eval]
      change ((rows i).map _).sum=ν.map (L i)
      exact hMix.trans (congrArg (ν.map) hzero)
    have hIndexed : ((rows i).map (fun q=>q.1 • ν.map (eval q.2))).sum=
        ∑ j : J i,(q i j).1 • ν.map (eval (q i j).2) := by
      conv_lhs => rw [←List.ofFn_get (rows i)]
      simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,q]
      rfl
    rw [←hList,hIndexed]
    apply Finset.sum_congr rfl
    intro j _
    have hTop : (q i j).1≠⊤ :=
      prefixRows_weight_ne_top p A w r L initial N ρ i hp _ (List.get_mem (rows i) j)
    have hEval : scaleTranslate (ν.map (C i j)) ρ (D i j)=ν.map (eval (q i j).2) := by
      rw [scaleTranslate,Measure.map_map (by fun_prop) (C i j).continuous.measurable]
      congr 1
      funext x
      change ρ • (ρ⁻¹ • (q i j).2.linear x)+(q i j).2.offset=
        (q i j).2.linear x+(q i j).2.offset
      rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
    change (q i j).1 • (ν.map (eval (q i j).2))=
      ENNReal.ofReal (p' i j) • scaleTranslate (ν.map (C i j)) ρ (D i j)
    rw [hEval,show ENNReal.ofReal (p' i j)=(q i j).1 from ENNReal.ofReal_toReal hTop]
  exact band_arrayLaw_of_finite_child_mixtures ν L p' D C χ hχ hρ y
    (fun _ _=>ENNReal.toReal_nonneg) hParts

#print axioms exact_band_transport_of_first_stopped_arrays
end PeakFlat.StoppedArrayTransport
