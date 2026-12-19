import ConditionalPowers.SupportedGainData
import ConditionalPowers.LocalFibreLower
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Filter Metric Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
namespace ConditionalPowers.QuantifiedCylinders
open TransferStops FirstGoodCylinders CylinderGain OrdinaryStop FibreMeasure

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Nonempty (A i)] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]

omit [DecidableEq I] [∀ i, Nonempty (A i)] [∀ i, Fintype (A i)] in
theorem rect_measurable (v : Rect A) : MeasurableSet (rectangle v) := by
  have eq : rectangle v = ⋂ i, ⋂ j : Fin (v i).length,
        (fun x : Addr A => x i (j:ℕ)) ⁻¹' {(v i).get j} := by ext x;simp [rectangle]
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    ((measurable_pi_apply (j:ℕ)).comp (measurable_pi_apply i)) (measurableSet_singleton _)

def Covers {k : ℕ} (μ : Measure (Addr A)) (Ω : Set (Addr A))
    (F : Addr A→EuclideanSpace ℝ (Fin k)) (d : ∀ i,A i→ℝ) (pad : ∀ i,A i)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ) :=
  ∀ a : ℕ, 0<a → ∃ P : Set (Rect A), (∀ v∈P,rectangle v⊆Ω) ∧
    (∀ᵐ x ∂μ.restrict Ω, x∈⋃ v∈P,rectangle v) ∧
    ∀ v∈P, HasGain (μ.restrict (rectangle v)) F d pad φ (1/(a:ℝ))

/-- Measurability of a chosen good family is not an extra hypothesis, since all
whole product words form a countable type. The family may be different for
every reciprocal clock loss. -/
theorem lower {k : ℕ} (μ : Measure (Addr A)) [IsFiniteMeasure μ] (Ω : Set (Addr A))
    (F : Addr A→EuclideanSpace ℝ (Fin k)) (hF : Measurable F) (G : Addr A→X) (hG : Measurable G)
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (D : ℝ) (hD : 0<D) (hd : ∀ i e,d i e≤D)
    (N : ℕ→I→ℕ) (hN : ∀ (n : ℕ) i x,(n:ℝ)≤elapsed (d i) x (N n i))
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ) (hone : ∫ x,φ x=1)
    (hc : Covers μ Ω F d pad φ) {t : ℝ} (he : exactLocal ((μ.restrict Ω).map G) t)
    (hDiam : ∀ v : Rect A, rectangle v ⊆ Ω → ∃ C:ℝ, 0≤C ∧
      ∀ n : ℕ, ∀ x∈rectangle v, ∀ z∈rectangle v,
      read d (fun _ => (n:ℝ)) (N n) (hN n) pad x = read d (fun _ => (n:ℝ)) (N n) (hN n) pad z →
      dist (G z) (G x) ≤ C*Real.exp (-(n:ℝ))) :
    ∀ᵐ y ∂(μ.restrict Ω).map F, ∀ᵐ z ∂(condDistrib id F (μ.restrict Ω) y).map G, ∀ b<t-k,
       ∀ᶠ r : ℝ in 𝓝[>] 0,b<localSlope ((condDistrib id F (μ.restrict Ω) y).map G) z r := by
  classical
  let ε (j : ℕ) := 1/(((k:ℝ)+1)*((j:ℝ)+1))
  have hε (j : ℕ) : 0<ε j := by dsimp [ε]; positivity
  let s (j : ℕ) := (k:ℝ)*(1+ε j)
  have h (j : ℕ) : ∀ᵐ y ∂(μ.restrict Ω).map F, ∀ᵐ z ∂(condDistrib id F (μ.restrict Ω) y).map G,
      ∀ b<t-s j, ∀ᶠ r : ℝ in 𝓝[>] 0,b<localSlope ((condDistrib id F (μ.restrict Ω) y).map G) z r := by
    have hpositive := hε j
    obtain ⟨a,ha⟩ := exists_nat_one_div_lt (show 0<ε j/(2+2*ε j) by positivity)
    obtain ⟨P,hin,hfull,hgain⟩ := hc (a+1) (Nat.succ_pos _)
    have hfull' : ∀ᵐ x ∂μ.restrict Ω,x∈⋃ v:P,rectangle v.val := by
      simpa only [iUnion_subtype] using hfull
    apply LocalFibreLower.glue (μ.restrict Ω) F hF G hG (fun v:P=>rectangle v.val)
      (fun v=>rect_measurable _) hfull' (by dsimp [s]; positivity) he
    intro v
    suffices H : LocalFibreLower.BallData (μ.restrict (rectangle v.val)) F G (s j) by
      simpa only [Measure.restrict_restrict_of_subset (hin v.val v.property)] using H
    obtain ⟨C,hC,hdiam⟩ := hDiam v.val (hin _ v.property)
    have hdel : 1/((a+1:ℕ):ℝ) ≤ ε j/(2+2*ε j) := by exact_mod_cast ha.le
    have hh := SupportedGainData.ball_data (μ.restrict (rectangle v.val)) F hF G hG d pad N hN φ hone
      (ε j) _ (hε j) hdel (hgain v.val v.property) D hD hd (rectangle v.val) (rect_measurable _)
      (ae_restrict_mem (rect_measurable _)) C hdiam
    filter_upwards [hh] with y ⟨T,B,hB,ht,hb⟩
    exact ⟨T,B,1+C,hB,by linarith,ht,by simpa [s,finrank_euclideanSpace_fin] using hb⟩
  have H := ae_all_iff.mpr h
  filter_upwards [H] with y hy
  filter_upwards [ae_all_iff.mpr hy] with z hz
  intro b hb
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0<t-k-b by linarith)
  apply hz j b
  have hk : (k:ℝ)*ε j ≤ 1/((j:ℝ)+1) := by
    dsimp [ε]
    have hk : (0:ℝ)< (k:ℝ)+1 := by positivity
    have hj : 0<(j:ℝ)+1 := by positivity
    field_simp
    linarith
  dsimp [s]
  linarith

#print axioms lower
end ConditionalPowers.QuantifiedCylinders
