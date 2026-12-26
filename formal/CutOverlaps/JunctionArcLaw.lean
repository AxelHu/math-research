import CutOverlaps.JunctionCarrier

/-! Smooth only the prices of the finitely many rotation words. The envelope need not be measurable. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {r t : ℝ}

def prices (μ : Measure Γ) (r : ℝ) (q : I → ℝ) (p : I → Γ) (cost : I → ℝ) (x : Γ) :=
  mean q fun i => double μ r (p i) x * cost i

theorem price_cont (cost : I → ℝ) : Continuous (prices μ r q p cost) :=
  mean_cont (u := fun i x => double μ r (p i) x * cost i) q
    fun i => (double_density μ r (p i)).cont.mul continuous_const

theorem average (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (r : ℝ) (q : I → ℝ) (p : I → Γ) (cost : I → ℝ) :
    (∫ x, prices μ r q p cost x ∂μ) = mean q cost := by
  unfold prices
  rw [mean_integral (u := fun i x => double μ r (p i) x * cost i) μ q
    (fun i => (double_density μ r (p i)).cont.mul continuous_const)]
  simp only [integral_mul_const,fun i => (double_density μ r (p i)).mean,one_mul]

theorem price_cap (sp : Spread μ r q p) (pr : 0 < r) (cost : I → ℝ)
    (x : Γ) {b : ℝ} (nb : 0 ≤ b)
    (bd : ∀ i, 0 < q i → dist (p i) x < 2*r → cost i ≤ b) :
    prices μ r q p cost x ≤ 5/2*b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sp.high x) nb)
  unfold prices broad mean
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (sp.prob.1 i).eq_or_lt with zero|live
  · simp [← zero]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ live.le
  rcases lt_or_ge (dist (p i) x) (2*r) with near|far
  · exact mul_le_mul_of_nonneg_left (bd i live near) ((double_density μ r (p i)).nn x)
  simp only [double_zero μ pr far,zero_mul,le_refl]

end ArcTest
end CutOverlaps.History.Junction
end

/-! Average a finite arc against the atomic law. Only a pointwise bound on the sum of its errors is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {r t : ℝ}

theorem transfer (sp : Spread μ r q p) (pr : 0 < r) (cost : I → ℝ)
    {m : ℕ} (hm : 0 < m) (h : Fin m → Γ) {η : ℝ}
    (bound : ∀ x : Γ, ∃ b : Fin m → ℝ, (∀ j, 0 ≤ b j) ∧ ∑ j, b j ≤ m * η ∧
      ∀ i, 0 < q i → ∀ j, dist (p i) ((h j)⁻¹ * x) < 2*r → cost i ≤ b j) :
    mean q cost ≤ 5/2 * η := by
  let f := prices μ r q p cost
  let g (j : Fin m) (x : Γ) := f ((h j)⁻¹ * x)
  have ig (j) (_ : j ∈ Finset.univ) : Integrable (g j) μ :=
    integ μ ((price_cont cost).comp (continuous_const.mul continuous_id))
  have bd (x : Γ) : ∑ j, g j x ≤ 5/2 * (m * η) := by
    obtain ⟨b,nn,cap,env⟩ := bound x
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 5/2))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => price_cap sp pr cost _ (nn j) fun i hi => env i hi j
  have a := integral_mono (μ := μ) (integrable_finset_sum _ ig) (integrable_const _) bd
  rw [integral_finset_sum _ ig,integral_const,probReal_univ,one_smul] at a
  have eq (j) : (∫ x, g j x ∂μ) = mean q cost :=
    (integral_mul_left_eq_self f (h j)⁻¹).trans (average μ r q p cost)
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  exact le_of_mul_le_mul_left (a.trans_eq (by ring)) (by exact_mod_cast hm : (0 : ℝ) < m)

end ArcTest
end CutOverlaps.History.Junction
end

/-! The test uses a common arc for all words in a single ratio and rotation coset. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A : Type*} [Fintype K] {s : A → RatioMark K} {n : ℕ}
    {t η : ℝ} {f : Word A n → ℝ}

def ArcPrice (s : A → RatioMark K) (t η : ℝ) (f : Word A n → ℝ) : Prop :=
  ∀ d : ℝ, ∀ U ∈ hull s, ∃ (m : ℕ) (h : Fin m → CompactTurn.kernel s), 0 < m ∧
    ∀ x : CompactTurn.kernel s, ∃ b : Fin m → ℝ, (∀ j, 0 ≤ b j) ∧ ∑ j, b j ≤ m * η ∧
      ∀ w : Word A n, (readWord s w).ratio = d → ∀ j,
        dist (readWord s w).unitaryPart (((h j)⁻¹ * x).val * U) ≤ t → f w ≤ b j

theorem mean_atoms {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {u : Measure X} {S : Finset X} (z : u (↑S : Set X)ᶜ = 0)
    {F : X → ℝ} (i : Integrable F u) :
    (∫ x, F x ∂u) = mean (Layer.atoms S u) (F ∘ Subtype.val) := by
  have eq := Measure.restrict_eq_self_of_ae_mem (μ := u) (s := ↑S) (ae_iff.mpr z)
  calc
    _ = ∫ x in (↑S : Set X), F x ∂u := by rw [eq]
    _ = _ := by
      rw [setIntegral_finset S i.integrableOn,← Finset.sum_attach]
      rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] {p : Law A}
    [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {r : ℝ}

omit [Countable A] in
theorem single (bd : ArcPrice s t η f) (pc : 0 < r) (small : 2*r ≤ t)
    {u : Measure (Word A n)} (i : Integrable f u) (ok : Bridge.spreadWords μ r n u) :
    (∫ w, f w ∂u) ≤ 5/2 * η := by
  obtain ⟨S,z,d,U,p,hu,su,sp⟩ := ok
  obtain ⟨m,h,hm,cap⟩ := bd d U hu
  rw [mean_atoms z i]
  apply transfer sp pc _ hm h
  intro x
  obtain ⟨b,nb,sb,env⟩ := cap x
  refine ⟨b,nb,sb,?_⟩
  intro w nw j close
  obtain ⟨rat,unit⟩ := su w nw.ne'
  apply env w.val rat j
  change (readWord s w.val).unitaryPart = (p w).val * U at unit
  rw [unit,dist_gap,Rotor.right]
  exact close.le.trans small

end ArcTest
end CutOverlaps.History.Junction
end

/-! Integrate over the whole menu without choosing conditional mixtures measurably. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A : Type*} [Fintype K] {s : A → RatioMark K} {n : ℕ}
    {t η : ℝ} {f : Word A n → ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] {p : Law A}
    [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {r : ℝ}

def Tests (s : A → RatioMark K) (t : ℝ) (ν : Measure (Word A n)) : Prop :=
  ∀ (f : Word A n → ℝ), (∀ w, |f w| ≤ 1) → ∀ η, ArcPrice s t η f →
    (∫ w, f w ∂ν) ≤ 5/2 * η

theorem blend (E : Layer.Ensemble p n (Bridge.spreadWords μ r))
    (pc : 0 < r) (small : 2*r ≤ t) : Tests s t E.blend := by
  intro f hf η bd
  haveI : ∀ i, IsProbabilityMeasure (E.q i) := fun i => (E.prob i).1
  have int (i) : Integrable f (E.q i) :=
    (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hf w)
  have ok (i) (_ : i ∈ Finset.univ) : Integrable f (ENNReal.ofReal (E.a i) • E.q i) :=
    (int i).smul_measure ENNReal.ofReal_ne_top
  rw [Layer.Ensemble.blend,integral_finset_sum_measure ok]
  calc
    _ ≤ ∑ i, E.a i * (5/2*η) := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_smul_measure,ENNReal.toReal_ofReal (E.weights.1 i),smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (single bd pc small (int i) (E.good i)) (E.weights.1 i)
    _ = 5/2 * η := by rw [← Finset.sum_mul,E.weights.2,one_mul]

end ArcTest
end CutOverlaps.History.Junction
end

/-! A single sequence of comparison laws for all logarithmic windows. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A : Type*} [Fintype K] {s : A → RatioMark K} {n : ℕ}
    {t η : ℝ} {f : Word A n → ℝ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] {p : Law A}

structure Plan (p : Law A) (s : A → RatioMark K) where
  k : ℕ
  n : ℕ
  e : ℕ → ℕ
  big : 2 ≤ k
  pos : 0 < n
  fast : Offer.superlinear e
  law : ∀ j : ℕ, Measure (Word A (k^(j+2)*n))
  prob : ∀ j, IsProbabilityMeasure (law j)
  dom : ∀ j, law j ≤ (16 : ℝ≥0∞) • Layer.source p _
  tests : ∀ j, Tests s (period (e j)) (law j)

theorem plans [Nonempty A] (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    (s : A → RatioMark K) : Nonempty (Plan p s) := by
  let H := CompactTurn.kernel s
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : CompactSpace H := isCompact_iff_compactSpace.mp
    (derived_closed (hull s)).isCompact
  letI : PreconnectedSpace H := isPreconnected_iff_preconnectedSpace.mp (kernel_connected s)
  let μ := Cone.haar H
  have input : Sieve.Input μ := ⟨Cone.ratios H μ,Covar.derived_speeds (hull s)⟩
  obtain ⟨a,e,fast,pa,good,price⟩ := Pool.diagonal input (B := 1) one_pos
  obtain ⟨k,n,big,pn,av⟩ := Bridge.growing tr pos a (pa 0) good
  let E (j : ℕ) := (av (j+1)).some
  refine ⟨⟨k,n,e,big,pn,fast,fun j => (E j).blend,fun j => (E j).blend_prob,
    fun j => (E j).blend_le,fun j => blend (E j) (pa (j+2)) ?_⟩⟩
  linarith only [price j,pa (j+2)]

end ArcTest
end CutOverlaps.History.Junction
end
