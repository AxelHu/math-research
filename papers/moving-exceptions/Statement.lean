import MovingExceptions

/-! Independent restatements. Expand the target loss and the exceptional
rank condition. In particular the tensor and polynomial first charges
are not supplied to either product calculation. -/

namespace MovingExceptionsCheck

open MovingExceptions Module Submodule MvPolynomial MeasureTheory

theorem incidence {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ 1) {d : ℕ} (hd : 0 < d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (E : ι → Set α) (he : ∀ i, MeasurableSet (E i))
    {a δ ε : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (thick : ∀ i, a ≤ μ.real (E i))
    (ok : ∀ n : ℕ, (Fin n → ι) → Prop) [∀ n t, Decidable (ok n t)]
    (start : ∀ t, ok 0 t)
    (step : ∀ n < d, ∀ t, ok n t →
      ∑ i, (if ok (n+1) (Fin.snoc t i) then 0 else w i) ≤ ε)
    (joint : ∀ t : Fin d → ι, ok d t → μ.real (⋂ i, E (t i)) ≤ δ) :
    (a * ∑ i, w i) ^ d ≤ δ + d * ε := by
  refine adaptive_incidence hμ hd w hw hs E he ha hδ hε thick ok start ?_ joint
  intro n hn t ht
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (step n hn t ht)
  by_cases h : ok (n+1) (Fin.snoc t i) <;> simp [miss,h]

theorem plane {r : ℕ} (A : Submodule ℝ ((Fin r → ℝ) → ℝ))
    (ha : ∀ f ∈ A, AnalyticOnNhd ℝ f Set.univ) :
    ∃ (j : ℕ) (x : Fin r → ℝ) (c : Fin j ↪ Fin r),
      j = finrank ℝ (gradientSpace (A : Set _) x) ∧
      ∀ f ∈ A, ∀ g ∈ A, (∀ t, f (x + axis c t) = g (x + axis c t)) → f = g := by
  obtain ⟨j,x,c,hj,h⟩ := faithful_plane (A : Set ((Fin r → ℝ) → ℝ)) (fun f hf => ha f hf)
  refine ⟨j,x,c,hj,fun f hf g hg he => sub_eq_zero.mp ?_⟩
  exact h _ (A.sub_mem hf hg) fun t => sub_eq_zero.mpr (he t)

variable {W K E X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [Field K] [Algebra ℝ K]
  [AddCommGroup E] [Module K E] [Module ℝ E] [IsScalarTower ℝ K E] [FiniteDimensional K E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem polynomial {d r k s : ℕ} (Ω : Set X) (ho : IsOpen Ω) (hc : IsConnected Ω)
    [Algebra (analyticRing Ω) K] [IsFractionRing (analyticRing Ω) K]
    [IsScalarTower ℝ (analyticRing Ω) K]
    (P : Submodule ℝ W) (f : P →ₗ[ℝ] MvPolynomial (Fin r) ℝ)
    (hf : Function.Injective f) (hn : (r+d+1).choose (d+1) ≤ finrank ℝ P)
    (hp : ∀ x, (f x).totalDegree ≤ d+1)
    (m : MonomialOrder (Fin r)) (φ : MvPolynomial (Fin r) ℝ →+* K)
    (hφ : Function.Injective φ) (D : W →ₗ[ℝ] E) (T : (Fin r → K) →ₗ[K] E)
    (chain : ∀ x : P, D x.val = T (fun i => φ (pderiv i (f x))))
    (a : Fin k → W) (J : Submodule ℝ (Fin k → W))
    (vel : ∀ b : J, AdmissibleVelocity K D a b.val)
    (bad : finrank K (rowSpace K D a) < k ∨
      ∃ u : Fin k → K, combine D u a ≠ 0 ∧ ∀ b : J, combine D u b.val ∈ rowSpace K D a)
    (hv : finrank K (rowSpace K D a) ≤ finrank K T.range)
    (hw : s ≤ finrank K T.range - finrank K (rowSpace K D a) + k)
    (hk : k < s) :
    finrank ℝ J + ((r+d+1).choose (d+1) - (r-(s-1)+d+1).choose (d+1)) + 1 ≤
      k * finrank ℝ W + k := by
  simpa [loss,count,finrank_pi_fintype] using
    polynomial_price Ω ho hc (d := d) (o := 1) P f hf
      (by simpa only [count,Fintype.card_fin] using hn) (Or.inl ⟨rfl,hp⟩)
      m φ hφ D T chain a J vel (by simpa only [Defect,Fintype.card_fin] using bad) hv
      (s := s) (by simpa using hw) (by simpa using hk)

theorem product {r k s : ℕ} {N : ℕ → ℕ} (Ω : Set X) (ho : IsOpen Ω) (hc : IsConnected Ω)
    [Algebra (analyticRing Ω) K] [IsFractionRing (analyticRing Ω) K]
    [IsScalarTower ℝ (analyticRing Ω) K]
    (hs : Antitone N) (hn : ∀ i, 2 ≤ N i)
    (g : ∀ i : Fin r, Fin (N i.val) → ℝ → ℝ)
    (hi : ∀ i, LinearIndependent ℝ (g i))
    (ha : ∀ i j, AnalyticOnNhd ℝ (g i j) Set.univ)
    (P : Submodule ℝ W) (e : P ≃ₗ[ℝ] tensorSpace g)
    (y : X → Fin r → ℝ) (hy : AnalyticOnNhd ℝ y Ω) (hopen : (interior (y '' Ω)).Nonempty)
    (D : W →ₗ[ℝ] E) (T : (Fin r → K) →ₗ[K] E)
    (chain : ∀ x : P, D x.val = T (analyticGradient
      ((algebraMap (analyticRing Ω) K).comp (pullAnalytic Ω y hy).toRingHom)
      (e x).val (tensor_analytic g ha _ (e x).property)))
    (a : Fin k → W) (J : Submodule ℝ (Fin k → W))
    (vel : ∀ b : J, AdmissibleVelocity K D a b.val)
    (bad : Defect K D a J)
    (hv : finrank K (rowSpace K D a) ≤ finrank K T.range)
    (hw : s ≤ finrank K T.range - finrank K (rowSpace K D a) + k)
    (hk : k < s) :
    finrank ℝ J + (((∏ i ∈ Finset.Ico (r-(s-1)) r, N i)-1) *
      ∏ i ∈ Finset.range (r-(s-1)), N i) + 1 ≤ k * finrank ℝ W + k := by
  simpa [tensorLoss_factor,tensorSize,finrank_pi_fintype] using
    tensor_price Ω ho hc hs hn hn (fun _ _ => le_rfl) g hi ha P e y hy hopen D T chain a J
      vel bad hv (s := s) (by simpa using hw) (by simpa using hk)

#print axioms incidence
#print axioms plane
#print axioms polynomial
#print axioms product

end MovingExceptionsCheck

namespace MovingExceptionsCheck
open MovingExceptions MovingExceptions.FourVariables Module MeasureTheory

theorem comparison :
    finrank ℝ family = 49 ∧ finrank ℝ Rows = 147 ∧
    (∀ p < 3, 11+p ≤ (3-p-1)*drop 1 + drop (1+p)) ∧
    (∀ p < 3, 12 ≤ (3-p)*(drop (1+p)-p)) ∧
    dimH (encode '' good) + 11 = dimH (Set.univ : Set Rows) :=
  ⟨dim,chart_dimensions.1,charge_eleven,
    fun p hp => quotient_cost.1 ⟨p,hp⟩,ambient_codimension⟩

theorem chart {K : Set ℝ} (hk : volume K = 0) :
    ∃ S : Set Rows, dimH S = 136 ∧ ∀ a ∈ S,
      (∀ i, (fun z => observe a z i) ∈ family) ∧
        volume (observe a '' {z : Fin 4 → ℝ | z 0 ∈ K}) = 0 :=
  ⟨encode '' good,chart_dimension,fun a ha =>
    ⟨observation_mem a,chart_null _ K hk (fun _ h => h) a ha⟩⟩

#print axioms comparison
#print axioms chart

end MovingExceptionsCheck

namespace MovingExceptionsCheck
open MovingExceptions MovingExceptions.Fixed.Quadratic Module MeasureTheory Filter Topology
open scoped ENNReal

theorem pair_quadratic {m : Fin 3 → ℕ} (K : Fin 4 → Set ℝ)
    (hm : ∀ i, 1 < m i) (hk : ∀ i : Fin 3, K i.castSucc ⊆ Set.Icc 0 1)
    (b s : ∀ i, Fin (m i) → ℝ)
    (hs : ∀ i j, |s i j| ≤ (m i : ℝ)^(-(8:ℝ)/5))
    (he : ∀ i : Fin 3, K i.castSucc =
      ⋃ j, (fun x => b i j + s i j * x) '' K i.castSucc) :
    LinearIndependent ℝ (fun a (x : Fin 4 → ℝ) => ∏ i, (x i : ℝ) ^ (exponents a i).val) ∧
    (∀ e : Fin 4 → Fin 3, (∑ i, (e i).val) ≤ 2 ↔ ∃ a, ∀ i, exponents a i = e i) ∧
    dimH (Set.univ : Set (Fin 2 → (Fin 10 ⊕ Fin 5) → ℝ)) = 30 ∧
    20 ≤ dimH {a : Fin 2 → (Fin 10 ⊕ Fin 5) → ℝ |
      volume ((fun (x : Fin 4 → ℝ) (j : Fin 2) =>
        ∑ c, a j c * ∏ i, x i ^ (exponents c i).val) '' (Set.pi Set.univ K)) = 0} :=
  ⟨polynomial_basis.1,polynomial_basis.2,quadratic_ten K hm hk b s hs he⟩

theorem pin_equations {X E Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u v k : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hu : u < k) (he : (u : ℝ) + a ≤ k)
    (S : Set (X × (Fin (k-u) → E)))
    (f : Fin (k-u) → Y × E → ℝ) (A : Type*)
    (h : ∀ x ∈ S, ∀ i : Fin (k-u),
      ∃ (z : A → X → Y) (b : A) (D : A → X →L[ℝ] Y) (L : A → Y × E →L[ℝ] ℝ),
        (∀ j, HasStrictFDerivAt (z j) (D j) x.1) ∧
        (∀ j, HasStrictFDerivAt (f i) (L j) (z j x.1,x.2 i)) ∧
        v-u+1 ≤ finrank ℝ (Submodule.span ℝ (Set.range (fun j =>
          (L j - L b).comp (ContinuousLinearMap.inr ℝ Y E)))) ∧
        ∀ j, ∀ᶠ y in 𝓝[S] x, f i (z j y.1,y.2 i) = f i (z b y.1,y.2 i)) :
    dimH S ≤ ↑(finrank ℝ (X × (Fin (k-u) → E)) -
      (max 1 ⌈a⌉₊) * (v + max 1 ⌈a⌉₊ - k + 1)) := by
  apply Pins.individual_pins ha hu he S f A
  intro x hx i
  obtain ⟨z,b,D,L,hz,hf,hd,heq⟩ := h x hx i
  exact ⟨z,b,D,L,hz,hf,hd,heq⟩

#print axioms pair_quadratic
#print axioms pin_equations
end MovingExceptionsCheck

namespace MovingExceptionsCheck
open MovingExceptions MovingExceptions.ThreeRows Module MeasureTheory
open scoped ENNReal

theorem three_quadratics {m : Fin 8 → ℕ} (K : Fin 8 → Set ℝ)
    (hm : ∀ i, 1 < m i) (hk : ∀ i, K i ⊆ Set.Icc 0 1)
    (b s : ∀ i, Fin (m i) → ℝ)
    (hs : ∀ i j, |s i j| ≤ (m i : ℝ)^(-(25:ℝ)/6))
    (he : ∀ i, K i = ⋃ j, (fun x => b i j + s i j * x) '' K i)
    (S : Set X) (hS : ∀ x ∈ S, ∀ i, x (.inl i) ∈ K i) :
    LinearIndependent ℝ term ∧ Function.Surjective word ∧
    dimH (Set.univ : Set (Fin 3 → Term → ℝ)) = 198 ∧
    ∃ R : Set (Fin 3 → Term → ℝ), dimH R = 166 ∧
      ∀ a ∈ R, volume ((fun x i => ∑ j, a i j * term j x) '' S) = 0 :=
  thirty_two K hm hk b s hs he S hS

theorem degree_endpoints (b v k D e : ℕ) (he : 1 ≤ e) (hd : e ≤ D) :
    Nat.multichoose (b+v) e - Nat.multichoose b e +
      k * (∑ j ∈ Finset.range (D+1),
        if (D:ℤ) - e*j < 0 then 0 else Nat.multichoose b ((D:ℤ) - e*j).toNat) ≤
    max (v + k * Nat.multichoose (b+1) D)
        (Nat.multichoose (b+v) D - Nat.multichoose b D + k * (Nat.multichoose b D + 1)) :=
  Generator.generator_ends b v k he hd

#print axioms three_quadratics
#print axioms degree_endpoints
end MovingExceptionsCheck

namespace MovingExceptionsCheck
open MovingExceptions.Strips Module MeasureTheory Metric
open scoped Classical

/-- The adaptive strip lemma with the flatness test, the row criterion,
the bad weight and the integral all written directly. -/
theorem varying_scales {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    (μ : Measure E) [IsFiniteMeasure μ] (hu : μ.real Set.univ ≤ 1)
    {d K m : ℕ} (hd : 0 < d) (hdim : d ≤ finrank ℝ E)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (S : ι → Set E) (hm : ∀ i, MeasurableSet (S i))
    {A B p r t δ β ρ : ℝ} (ht : 0 < t) (hp : 0 < p) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hr : 2^β * ρ < 1)
    (h₀ : 1 ≤ m) (hb : d*(B*t+r) < (m:ℝ)*p*t) (hK : 1 ≤ δ*m*2^K)
    (flat : ∀ P : AffineSubspace ℝ E, (P : Set E).Nonempty →
      finrank ℝ P.direction + d = finrank ℝ E →
      μ.real {x | infDist x (P : Set E) ≤ t} ≤ δ)
    (bad : ∀ J : Submodule ℝ E, finrank ℝ E < finrank ℝ J + d → ∀ j < K,
      (∑ i, if ∃ (f : E →L[ℝ] ℝ) (c : ℝ) (v : E), ‖f‖ ≤ B ∧
        (∀ x ∈ S i, |f x - c| ≤ r) ∧ v ∈ J ∧ ‖v‖ ≤ 1 ∧ p/2^j ≤ |f v| then 0 else w i)
        ≤ A * ρ^j) :
    (∫ x, (∑ i, (S i).indicator (fun _ => w i) x)^d ∂μ) ≤
      δ^β * ((m:ℝ)^β * (1 + 2^β * A/(1 - 2^β*ρ)))^d := by
  have hf : Flat μ d t δ := fun P hn hp => flat P hn (by omega)
  have hbad : ∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      ∀ j < K, ∑ i, w i * MovingExceptions.miss (Pivot (S i) B (p/2^j) r J) ≤ A*ρ^j := by
    intro n hn J hJ j hj
    apply le_trans _ (bad J (by omega) j hj)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    unfold MovingExceptions.miss Pivot
    split <;> simp only [mul_zero,mul_one]
  have h := (dyadic hd hu w hw hs hm (a:=0) le_rfl (fun _ => measureReal_nonneg)
    ht hp hδ.le hβ.le hβ' hA hρ hr h₀ (by rw [← mul_assoc]; exact hb)
    (by rw [← mul_assoc]; exact hK) hf hbad).1
  simpa only [loss,div_eq_mul_inv,one_mul] using h

theorem preserve_radius {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (J : Submodule ℝ X) [J.HasOrthogonalProjection] (T : X →L[ℝ] W)
    (hT : ∀ x, ‖T x‖ = ‖J.orthogonalProjection x‖) (c : W) :
    ∃ y : J, ∀ r : ℝ, ∀ x : X, dist (T x) c ≤ r → dist (J.orthogonalProjection x) y ≤ r := by
  obtain ⟨y,h⟩ := pullback_ball hT c
  exact ⟨y,fun r x hx => h r (a:=x) hx⟩

#print axioms varying_scales
#print axioms preserve_radius
#print axioms MovingExceptions.Strips.ball_weight
end MovingExceptionsCheck

namespace MovingExceptionsCheck
open MovingExceptions.Motion MovingExceptions.Strips Set Module Function Metric
variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k m : ℕ}

/-- A frame and its source witness may depend on each other. A common
source witness for all subspaces is not required. -/
theorem score_test [FiniteDimensional ℝ E] (P : E × Y → X →L[ℝ] Target k) (a : E) (x : Y)
    (ha : AnalyticAt ℝ P (a,x)) (hr : Surjective (P (a,x)))
    (hs : ∀ J : Submodule ℝ E, finrank ℝ J = m → ∀ r : ℝ, 0 < r →
      ∃ y ∈ closedBall x r,
        Submodule.span ℝ {w | ∃ u ∈ J, ∃ v, P (a,y) v = 0 ∧
          (fderiv ℝ P (a,y) (u,0)) v = w} = ⊤) :
    IsCompact (frames E m) ∧ ∀ u ∈ frames E m,
      AnalyticAt ℝ (score P) ((a,u),x) ∧ ∀ r : ℝ, 0 < r →
        ∃ y ∈ closedBall x r, 0 < score P ((a,u),y) := by
  refine ⟨compact_frames m, fun u hu => ⟨analytic_score ha hr, ?_⟩⟩
  intro r hr'
  obtain ⟨y,hy,h⟩ := hs _ (dim_frame hu) r hr'
  exact ⟨y,hy, positive h⟩

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem pull_to_cylinders {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (ξ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ξ] (f : Ω → Y)
    (hf : AEMeasurable f ξ) (V : Set Y) (D : Set Ω) (hd : Set.MapsTo f D V)
    (g : Y → ℝ) (A τ : ℝ)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → (ξ.map f).real {x | x ∈ V ∧ g x ≤ r} ≤ A*r^τ) :
    ∀ r : ℝ, 0 < r → r ≤ 1 → ξ.real {z | z ∈ D ∧ g (f z) ≤ r} ≤ A*r^τ :=
  Sublevel.pull h hf rfl hd

#print axioms score_test
#print axioms pull_to_cylinders
#print axioms MovingExceptions.Motion.test_bounds
#print axioms MovingExceptions.Motion.prepare
#print axioms MovingExceptions.Motion.common_radius
#print axioms MovingExceptions.Strips.with_tubes
end MovingExceptionsCheck
