import MultiplicativeConvolutions.ApproximateBySeparatedSubsystem
import MultiplicativeConvolutions.ProductObservation

/-! Reduction from the stated compact-set question to the analytical
probability-law theorem. Positive-dimensional factors use their actual
separated subsystems, and dimension-zero factors use nonzero atoms.
The measure theorem remains an explicit input. -/
noncomputable section
namespace MultiplicativeConvolutions.SetProductReduction

open Set MeasureTheory MeasureTheory.Measure Metric Finset
open MultiplicativeConvolutions.SeparatedSubsystemCylinders
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CompactSubsystemDimension
open MultiplicativeConvolutions.PrefixFrostmanMass
open MultiplicativeConvolutions.ApproximateBySeparatedSubsystem
open MultiplicativeConvolutions.ProductObservation
open scoped ENNReal NNReal

theorem line_similarity_affine {E : Set ℝ} (F : Similarity E)
    (h : 0<F.ratio) :
    ∃ b c : ℝ, |c|=F.ratio ∧ ∀ x,F.map x=b+c*x := by
  let b := F.map 0
  let c := F.map 1-F.map 0
  have H (x y : ℝ) : |F.map x-F.map y|=F.ratio*|x-y| := by
    simpa only [Real.dist_eq] using F.dist_mul x y
  have hc : |c|=F.ratio := by simpa [c] using H 1 0
  have hc0 : c≠0 := by
    intro he
    rw [he,abs_zero] at hc
    exact h.ne' hc.symm
  have H₂ (x y : ℝ) : (F.map x-F.map y)^2=F.ratio^2*(x-y)^2 := by
    have T := congrArg (fun z : ℝ=>z^2) (H x y)
    simpa only [mul_pow,sq_abs] using T
  refine ⟨b,c,hc,fun x=>?_⟩
  apply (mul_left_cancel₀ hc0)
  dsimp [b,c]
  nlinarith only [H₂ x 0,H₂ x 1,H₂ 1 0]

structure Attractor (E : Set ℝ) where
  compact : IsCompact E
  center : ℝ
  center_mem : center∈E
  count : ℕ
  maps : Fin count→Similarity E
  a : ℝ
  β : ℝ
  D : ℝ
  a_pos : 0<a
  a_le_one : a≤1
  β_nonneg : 0≤β
  β_lt_one : β<1
  D_nonneg : 0≤D
  bounds : ∀ j,a≤(maps j).ratio ∧ (maps j).ratio≤β
  covers : ∀ x∈E,∃ j y,y∈E ∧ (maps j).map y=x
  diameter : ∀ x∈E,∀ y∈E,dist x y≤D

/-- A finite self-similar probability on the real line, in the paper's
signed affine sense. Positive weights sum to one, and no similarity has
zero or unit contraction ratio. -/
def AffineStationary (ν : Measure ℝ) : Prop :=
  ∃ (m : ℕ) (weight : Fin m→ℝ≥0∞) (b c : Fin m→ℝ),
    (∀ j,0<weight j ∧ 0<abs (c j) ∧ abs (c j)<1) ∧
    (∑ j,weight j)=1 ∧ ν=∑ j,weight j • ν.map (fun x=>b j+c j*x)

theorem codedLaw_affineStationary {E : Set ℝ} {m : ℕ} [NeZero m] (C : CodingData E m)
    (hpos : ∀ j,0<(C.S j).ratio)
    (h : codedLaw C=∑ j : Fin m,symbol m {j} • (codedLaw C).map (C.S j).map) :
    AffineStationary (codedLaw C) := by
  choose b c hc hf using fun j=>line_similarity_affine (C.S j) (hpos j)
  refine ⟨m,fun j=>symbol m {j},b,c,fun j=>?_,?_,?_⟩
  · refine ⟨?_,by rw [hc]; exact hpos j,by rw [hc]; exact ((C.ratio_bounds j).2.trans_lt C.β_lt_one)⟩
    simp [symbol]
  · simpa only [Set.mem_univ,if_true,measure_univ] using
      MultiplicativeConvolutions.UniformSubsystemLaw.uniform_mixture_mass (m:=m) (Set.univ : Set (Fin m))
  · simpa only [show ∀ j,(C.S j).map=(fun x=>b j+c j*x) from fun j => funext (hf j)] using h

theorem dirac_affineStationary (x : ℝ) : AffineStationary (Measure.dirac x) := by
  refine ⟨1,fun _=>1,fun _=>x/2,fun _=>1/2,fun _=>by norm_num,by simp,?_⟩
  simp only [Fin.sum_univ_one,one_smul,Measure.map_dirac (f:=fun y : ℝ=>x/2+1/2*y) x]
  congr 1
  ring

theorem construct_factor_law (E : Set ℝ) (A : Attractor E) (hE : ∃ x∈E,x≠(0:ℝ))
    (s : ℝ≥0) (hs : s=0 ∨ (s:ℝ≥0∞)<dimH E) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν E=1 ∧ ν {0}≠1 ∧
      AffineStationary ν ∧ ∀ B : Set ℝ,0<ν B → (s:ℝ≥0∞)≤dimH B := by
  by_cases hp : s=0
  · obtain ⟨x,hx,hnz⟩ := hE
    refine ⟨Measure.dirac x,inferInstance,?_,?_,dirac_affineStationary x,?_⟩
    · rw [Measure.dirac_apply' _ A.compact.measurableSet]; simp [hx]
    · simp [hnz]
    · intro B _
      simp [hp]
  · have hsp : 0<s := pos_of_ne_zero hp
    obtain ⟨m,hm,C,hl,hν,hId,hLower⟩ := separated_subsystem_near_dimH E A.compact A.maps
      A.center A.center_mem A.a_pos A.a_le_one A.β_nonneg A.β_lt_one A.bounds A.covers
      A.D_nonneg A.diameter s hsp (hs.resolve_left hp)
    letI : NeZero m := ⟨hm⟩
    refine ⟨codedLaw C,inferInstance,hν,?_,codedLaw_affineStationary C hl hId,hLower⟩
    intro hin
    have h := hLower {0} (by rw [hin]; norm_num)
    simp [hp] at h


variable {I : Type*} [Fintype I]

theorem choose_strict_lower_exponents (A : I→Set ℝ) (h : 1<∑ i,dimH (A i)) :
    ∃ s : I→ℝ≥0, (1:ℝ≥0∞)<∑ i,(s i:ℝ≥0∞) ∧
      ∀ i,s i=0 ∨ (s i:ℝ≥0∞)<dimH (A i) := by
  have fin (i : I) : dimH (A i)≠⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
  let d (i : I) := (dimH (A i)).toReal
  let D := ∑ i,d i
  have sumFin : (∑ i,dimH (A i))≠⊤ := ENNReal.sum_ne_top.mpr (fun i _=>fin i)
  have HD : 1<D := by
    have H := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top sumFin).mpr h
    simpa only [ENNReal.toReal_one,ENNReal.toReal_sum (fun i _=>fin i),d,D] using H
  let q := (D+1)/(2*D)
  have hq : 0<q := by dsimp [q]; positivity
  have hq₁ : q<1 := (div_lt_one₀ (by positivity)).mpr (by linarith)
  have hqD : 1<q*D := by
    have H : q*(2*D)=D+1 := div_mul_cancel₀ _ (by positivity)
    linarith only [H,HD]
  let s (i : I) : ℝ≥0 := ⟨q*d i,mul_nonneg hq.le ENNReal.toReal_nonneg⟩
  refine ⟨s,?_,fun i=>?_⟩
  · have H : (∑ i,(s i:ℝ≥0∞)).toReal=q*D := by
      rw [ENNReal.toReal_sum (fun i _=>ENNReal.coe_ne_top)]
      simp only [ENNReal.coe_toReal]
      change (∑ i,q*d i)=q*∑ i,d i
      rw [Finset.mul_sum]
    apply (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr (fun i _=>ENNReal.coe_ne_top))).mp
    rwa [H,ENNReal.toReal_one]
  · by_cases hi : d i=0
    · left
      exact Subtype.ext (by change q*d i=0; rw [hi,mul_zero])
    · right
      apply (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (fin i)).mp
      rw [ENNReal.coe_toReal]
      change q*d i<d i
      exact (mul_lt_mul_of_pos_right hq₁ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hi))).trans_eq (one_mul _)

theorem set_product_from_measure_theorem (A : I→Set ℝ) (F : ∀ i,Attractor (A i))
    (hA : ∀ i,∃ x∈A i,x≠(0:ℝ)) (hDim : 1<∑ i,dimH (A i))
    (measureTheorem : ∀ (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)],
      (∀ i, AffineStationary (ν i)) → (∀ i,ν i {0}≠1) →
      (∃ s : I→ℝ≥0, (1:ℝ≥0∞)<∑ i,(s i:ℝ≥0∞) ∧
        ∀ i (B : Set ℝ),0<ν i B → (s i:ℝ≥0∞)≤dimH B) →
      (Measure.pi ν).map observation≪volume) :
    0<volume (observation '' Set.univ.pi A) := by
  obtain ⟨s,hSum,hlt⟩ := choose_strict_lower_exponents A hDim
  choose ν hp hCarry hNonzero hStationary hLower using fun i=>construct_factor_law (A i) (F i) (hA i) (s i) (hlt i)
  letI : ∀ i,IsProbabilityMeasure (ν i) := hp
  exact positive_product_of_ac A (fun i=>(F i).compact) ν (fun i=>
    (mem_ae_iff_prob_eq_one (F i).compact.measurableSet).mpr (hCarry i))
      (measureTheorem ν hStationary hNonzero ⟨s,hSum,hLower⟩)


end MultiplicativeConvolutions.SetProductReduction
