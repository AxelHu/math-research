import ConditionalPowers.GraphUpper

/-! The configuration-space bound from upper box covers in the set
argument. These are actual uniform finite covers, not an illicit product
inequality for Hausdorff dimension alone. -/

noncomputable section
open Metric MeasureTheory Measure Filter Topology Set
open scoped ENNReal NNReal

namespace ConditionalPowers.BoxProducts

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def radius (m : ℕ) : ℝ≥0∞ := (1/2)^m

lemma radius_pos (m : ℕ) : 0<radius m := ENNReal.pow_pos (by norm_num) _
lemma radius_finite (m : ℕ) : radius m≠∞ := by unfold radius; finiteness

/-- A dyadic-mesh definition of the upper box cover condition needed
here. Constants may vary with the strict exponent. -/
def coversAtMost (s : Set X) (d : ℝ≥0) : Prop :=
    ∀ t : ℝ, (d:ℝ)<t → ∃ C : ℝ≥0, ∀ᶠ m : ℕ in atTop,
      ∃ j : ℕ, ∃ A : Fin j → Set X,
        s ⊆ ⋃ i,A i ∧ (∀ i, ediam (A i) ≤ radius m) ∧
        (j:ℝ≥0∞) ≤ (C:ℝ≥0∞)*(radius m)^(-t)

def powerSet (s : Set X) (n : ℕ) : Set (Fin n → X) :=
    {x | ∀ i, x i∈s}

variable [SecondCountableTopology X]

/-- The exact upper bound on the dimension of a finite Cartesian power
for a set with the stated upper box covers. -/
theorem dimH_power (s : Set X) (d : ℝ≥0) (hs : coversAtMost s d) (n : ℕ) :
    dimH (powerSet s n) ≤ (n:ℝ≥0∞)*d := by
  classical
  apply dimH_le
  intro q hq
  by_contra! h
  have h' : (n:ℝ)*(d:ℝ)<q := by
    have H : ((n:ℝ≥0)*d:ℝ≥0) < q := ENNReal.coe_lt_coe.mp (by simpa only
      [ENNReal.coe_mul,ENNReal.coe_natCast] using h)
    exact_mod_cast H
  let t : ℝ := d+((q:ℝ)-n*d)/(n+1)
  have ht : (d:ℝ)<t := lt_add_of_pos_right _ (div_pos (by linarith) (by positivity))
  let p : ℝ := q-(n:ℝ)*t
  have hp : 0<p := by
    have D : 0<(n:ℝ)+1 := by positivity
    unfold p t
    -- The numerator of the remaining margin is q - n*d.
    field_simp [D.ne']
    linarith
  obtain ⟨C,hC⟩ := hs t ht
  have Every m (hm : ∃ j : ℕ, ∃ A : Fin j → Set X,
      s ⊆ ⋃ i,A i ∧ (∀ i, ediam (A i) ≤ radius m) ∧
        (j:ℝ≥0∞) ≤ (C:ℝ≥0∞)*(radius m)^(-t)) := hm
  choose! j A hA hdiam hcard using Every
  let W (m : ℕ) (b : Fin n → Fin (j m)) : Set (Fin n → X) := {x | ∀ i, x i ∈ A m (b i)}
  have hdW : ∀ᶠ m : ℕ in atTop, ∀ b, ediam (W m b)≤radius m := hC.mono fun m hm b =>
    ediam_le fun x hx y hy => edist_pi_le_iff.mpr fun i =>
      edist_le_of_ediam_le (hx i) (hy i) (hdiam m hm (b i))
  have cov : ∀ᶠ m in atTop, powerSet s n ⊆ ⋃ b,W m b := hC.mono fun m hm x hx => by
    choose b hb using fun i => mem_iUnion.mp (hA m hm (hx i))
    exact mem_iUnion.mpr ⟨b,hb⟩
  have r0 : Tendsto radius atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have bd := hausdorffMeasure_le_liminf_sum (q:ℝ) (powerSet s n) radius r0 W hdW cov
  have eb : ∀ᶠ m : ℕ in atTop, (∑ b, ediam (W m b) ^ (q:ℝ)) ≤
          ((C:ℝ≥0∞)^n) * (radius m)^p := by
    filter_upwards [hC,hdW] with m hm hd
    calc
      _ ≤ ∑ _ : Fin n → Fin (j m), (radius m)^(q:ℝ) :=
        Finset.sum_le_sum fun b _ => ENNReal.rpow_le_rpow (hd b) q.2
      _ = ((j m:ℝ≥0∞)^n) * (radius m)^(q:ℝ) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      _ ≤ (((C:ℝ≥0∞)*(radius m)^(-t))^n) * (radius m)^(q:ℝ) :=
        mul_le_mul_left (pow_le_pow_left' (hcard m hm) n) _
      _ = _ := by
        rw [mul_pow,mul_assoc, ←ENNReal.rpow_mul_natCast, ←ENNReal.rpow_add _
          _ (radius_pos m).ne' (radius_finite m)]
        have ex : -t*(n:ℝ)+(q:ℝ)=p := by dsimp [p]; ring
        rw [ex]
  have rlim : Tendsto (fun m => ((C:ℝ≥0∞)^n) * (radius m)^p) atTop (𝓝 0) := by
    -- Rewrite as a geometric decay in the mesh index.
    have rho' : ((1/2:ℝ≥0∞)^p)<1 := by
      rw [←ENNReal.one_rpow p]
      exact ENNReal.rpow_lt_rpow (by norm_num) hp
    have hr (m : ℕ) : (radius m)^p = ((1/2:ℝ≥0∞)^p)^m := by
      rw [radius,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,←ENNReal.rpow_mul_natCast,mul_comm]
    simp_rw [hr]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one rho')
      (Or.inr (by finiteness))
  have H := liminf_le_liminf eb
  rw [rlim.liminf_eq] at H
  exact ENNReal.top_ne_zero (hq.symm.trans (nonpos_iff_eq_zero.mp (bd.trans H)))

/-- Apply the configuration-space dimension bound to the full graph map. -/
theorem graph_upper_on_box_products {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (d : ℝ≥0) (hs : coversAtMost s d) {a n e : ℕ}
    (pins : Fin a → E) (edges : Fin e → GraphUpper.Edge E a n) :
    essSup (fun y => dimH (Coarea.fibre (powerSet s n) (GraphUpper.graph pins edges) y))
      (volume : Measure (Fin e → ℝ)) ≤ (n:ℝ≥0∞)*d-e :=
  (GraphUpper.graph_essSup _ _ _).trans (tsub_le_tsub_right (dimH_power s d hs n) _)


omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma cover_union {s t : Set X} {d : ℝ≥0} (hs : coversAtMost s d) (ht : coversAtMost t d) :
    coversAtMost (s∪t) d := by
  intro b hb
  obtain ⟨C,hC⟩ := hs b hb
  obtain ⟨D,hD⟩ := ht b hb
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with m hm hn
  obtain ⟨j,A,hA,hAd,hAj⟩ := hm
  obtain ⟨l,B,hB,hBd,hBl⟩ := hn
  let e : Fin (j+l) ≃ Fin j ⊕ Fin l := finSumFinEquiv.symm
  let W := Sum.elim A B ∘ e
  refine ⟨j+l,W,?_,?_,?_⟩
  · intro x hx
    rcases hx with hxs|hxt
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hA hxs)
      exact mem_iUnion.mpr ⟨e.symm (.inl i),by simpa [W] using hi⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hB hxt)
      exact mem_iUnion.mpr ⟨e.symm (.inr i),by simpa [W] using hi⟩
  · intro i
    rcases hi : e i with a|a
    · simpa [W,hi] using hAd a
    · simpa [W,hi] using hBd a
  · push_cast
    rw [add_mul]
    exact add_le_add hAj hBl

/-- The precise countable-compact-piece version used in passing to sets:
no individual bound on the upper box dimension of the entire union is
assumed, and the product can use different pieces in different factors. -/
theorem dimH_power_countable (s : ℕ → Set X) (d : ℝ≥0) (hs : ∀ m, coversAtMost (s m) d) (n : ℕ) :
    dimH (powerSet (⋃ m,s m) n) ≤ (n:ℝ≥0∞)*d := by
  classical
  let U (j : ℕ) := ⋃ m ∈ Finset.range (j+1), s m
  have hU (j : ℕ) : coversAtMost (U j) d := by
    induction j with
    | zero => simpa [U,Finset.range_one] using hs 0
    | succ j ih =>
        have H : U (j+1) = s (j+1)∪U j := by
          simp only [U,Finset.range_add_one (n:=j+1),Finset.mem_insert,iUnion_iUnion_eq_or_left]
        rw [H]
        exact cover_union (hs (j+1)) ih
  have eq : powerSet (⋃ m,s m) n = ⋃ j,powerSet (U j) n := by
    ext x
    refine ⟨fun hx => ?_,?_⟩
    · choose f hf using fun i : Fin n => mem_iUnion.mp (hx i)
      let j := Finset.univ.sup f
      refine mem_iUnion.mpr ⟨j,fun i => ?_⟩
      have hle : f i ≤ j := Finset.le_sup (Finset.mem_univ i)
      exact mem_iUnion.mpr ⟨f i,mem_iUnion.mpr ⟨by simpa using hle,hf i⟩⟩
    · intro hx i
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨m,hm⟩ := mem_iUnion.mp (hj i)
      obtain ⟨_,hm⟩ := mem_iUnion.mp hm
      exact mem_iUnion.mpr ⟨m,hm⟩
  rw [eq,dimH_iUnion]
  exact iSup_le fun j => dimH_power _ d (hU j) n

theorem graph_upper_on_countable_box_products {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (s : ℕ → Set E) (d : ℝ≥0) (hs : ∀ m, coversAtMost (s m) d) {a n e : ℕ}
    (pins : Fin a → E) (edges : Fin e → GraphUpper.Edge E a n) :
    essSup (fun y => dimH (Coarea.fibre (powerSet (⋃ m,s m) n) (GraphUpper.graph pins edges) y))
      (volume : Measure (Fin e → ℝ)) ≤ (n:ℝ≥0∞)*d-e :=
  (GraphUpper.graph_essSup _ _ _).trans (tsub_le_tsub_right (dimH_power_countable s d hs n) _)

end ConditionalPowers.BoxProducts
