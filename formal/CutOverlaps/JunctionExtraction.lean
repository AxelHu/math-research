import CutOverlaps.JunctionDisplacement
import CutOverlaps.JunctionSavings
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.Probability.Kernel.CompProdEqIff

/-! Selection from an event of positive edge-conditioned mass. Missed boundary pairs have a uniform product-law estimate. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}

def endsLaw (p : Law A) (r : ℕ) := (Layer.source p r).prod (Layer.source p r)

instance ends_prob (p : Law A) (r : ℕ) : IsProbabilityMeasure (endsLaw p r) := by
  unfold endsLaw
  infer_instance

omit [Countable A] in
theorem single (p : Law A) (a : Word A r) :
    (Layer.source p r).real {a} = mass p a :=
  map_measureReal_apply (measurable_block _ _) (measurableSet_singleton _)

omit [Countable A] in
theorem pair (p : Law A) (e : Word A r × Word A r) :
    (endsLaw p r).real {e} = mass p e.1 * mass p e.2 := by
  rcases e with ⟨a,b⟩
  rw [endsLaw,←singleton_prod_singleton,measureReal_prod_prod,single,single]

def valid (p : Law A) (h : r ≤ n) (P : List A → Prop) (V : Set (Word A n))
    (e : Word A r × Word A r) :=
  ∃ v ∈ V, 0 < mass p v ∧ Layer.edge h v = e ∧ P (List.ofFn v)

theorem missed (p : Law A) (h : r ≤ n) (P : List A → Prop) (V : Set (Word A n))
    (F : Finset (Word A r)) {c : ℝ}
    (hit : ∀ a ∈ F, ∀ b ∈ F, c * mass p a * mass p b ≤ (Layer.source p n).real
      {w | Layer.edge h w = (a,b) ∧ P (List.ofFn w)}) :
    c * (endsLaw p r).real {e | e.1 ∈ F ∧ e.2 ∈ F ∧ ¬valid p h P V e} ≤
      (Layer.source p n).real Vᶜ := by
  let T := (F ×ˢ F).filter fun e => ¬valid p h P V e
  let D := fun e => {w | Layer.edge h w = e ∧ P (List.ofFn w)}
  have sep : (↑T : Set _).PairwiseDisjoint D :=
    fun _ _ _ _ ne => disjoint_left.mpr fun _ a b => ne (a.1.symm.trans b.1)
  have eq : {e | e.1 ∈ F ∧ e.2 ∈ F ∧ ¬valid p h P V e} = ↑T := by
    ext e; simp [T,and_assoc]
  have fly : (⋃ e ∈ T, D e) ≤ᵐ[Layer.source p n] Vᶜ := by
    apply ae_iff_of_countable.mpr
    intro w hw hm hv
    obtain ⟨e,he,a,b⟩ := mem_iUnion₂.mp hm
    have pos : 0 < mass p w := by
      rw [←single]
      exact lt_of_le_of_ne measureReal_nonneg (Ne.symm
        (mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hw))
    exact (Finset.mem_filter.mp he).2 ⟨w,hv,pos,a,b⟩
  rw [eq,←sum_measureReal_singleton,Finset.mul_sum]
  have cmp : (Layer.source p n).real (⋃ e ∈ T, D e) ≤ (Layer.source p n).real Vᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae fly)
  apply le_trans _ cmp
  rw [measureReal_biUnion_finset sep (fun _ _ => (Set.to_countable _).measurableSet)]
  exact Finset.sum_le_sum fun e he => by
    obtain ⟨l,r⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    rw [pair,←mul_assoc]
    exact hit _ l _ r
end Contact
end CutOverlaps.History.Junction
end

/-! The exterior sends the independent splice to the product of past and coded-point marginals. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

def feature (S : Similarities A E) (x : Path A) := (past x,S.Y x)

omit [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem feature_m (S : Similarities A E) : Measurable (feature S) :=
  past_m.prodMk S.measurable

omit [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E]
    [BorelSpace E] in
theorem splice_read (S : Similarities A E) (x y : Path A) :
    feature S (splice 0 (x,y)) = (past x,S.Y y) := by
  apply Prod.ext
  · change past (splice 0 (x,y)) = past x
    funext i
    simp only [past,CommonStates.Process.cut,splice,if_pos (show -(i:ℤ)-1 < 0 by omega)]
  exact S.causal _ _ (by funext i; simp [splice])

omit [FiniteDimensional ℝ E] [BorelSpace E] [Countable A] [MeasurableSingletonClass A] in
theorem product_read (S : Similarities A E) (p : Law A) :
    (joint p.μ 0).map (feature S) = p.pasts.prod (S.measure p) := by
  rw [joint,Measure.map_map (feature_m _) (measurable_splice _),Law.pasts,Similarities.measure,
    Measure.map_prod_map _ _ past_m S.measurable]
  exact congrArg (fun f => (p.μ.prod p.μ).map f) (funext fun z => splice_read S z.1 z.2)

def observe (p : Law A) (S : Similarities A E) (v : Word A n) :=
  (p.μ.restrict {x | block 0 n x = v}).map (feature S ∘ exterior n)

instance observe_finite (p : Law A) (S : Similarities A E) (v : Word A n) :
    IsFiniteMeasure (observe p S v) := by unfold observe;infer_instance

omit [FiniteDimensional ℝ E] [BorelSpace E] [Countable A] [MeasurableSingletonClass A] in
theorem observe_mass (p : Law A) (S : Similarities A E) (v : Word A n) :
    (observe p S v).real univ = mass p v := by
  rw [observe,map_measureReal_apply ((feature_m S).comp (exterior_m n)) MeasurableSet.univ,
    preimage_univ,measureReal_def,Measure.restrict_apply_univ]
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [Countable A] [MeasurableSingletonClass A] in
theorem observe_read (p : Law A) (S : Similarities A E) (v : Word A n) {D : Set (Stream A × E)}
    (m : MeasurableSet D) :
    (observe p S v).real D / (observe p S v).real univ =
      outside p v (feature S ⁻¹' D) := by
  rw [observe, map_measureReal_apply ((feature_m S).comp (exterior_m n)) m,
    map_measureReal_apply ((feature_m S).comp (exterior_m n)) MeasurableSet.univ,
    preimage_univ,measureReal_def,measureReal_def,Measure.restrict_apply_univ,
    Measure.restrict_apply (((feature_m S).comp (exterior_m n)) m),inter_comm]
  rfl
end Contact
end CutOverlaps.History.Junction
end

/-! Domination of joint measures over one marginal passes to almost all of their rows. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge

theorem dominated_rows {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated Z X]
    {μ : Measure Z} [IsFiniteMeasure μ] {κ η : ProbabilityTheory.Kernel Z X}
    [IsFiniteKernel κ] [IsFiniteKernel η] (le : μ ⊗ₘ κ ≤ μ ⊗ₘ η) :
    ∀ᵐ z ∂μ, κ z ≤ η z := by
  have ac : ∀ᵐ z ∂μ, κ z ≪ η z :=
    (Measure.absolutelyContinuous_of_le le).kernel_of_compProd
  have eq : ∀ᵐ z ∂μ, κ z = η.withDensity (κ.rnDeriv η) z := by
    filter_upwards [ac] with z h using (Kernel.withDensity_rnDeriv_eq h).symm
  have rn : (fun x : Z × X => κ.rnDeriv η x.1 x.2) ≤ᵐ[μ ⊗ₘ η] 1 := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop)
    intro B mb _
    simp only [Pi.one_apply,MeasureTheory.setLIntegral_const,one_mul]
    refine le_trans ?_ (le B)
    rw [Measure.compProd_congr eq,Measure.compProd_withDensity,withDensity_apply _ mb]
    fun_prop
  filter_upwards [Measure.ae_ae_of_ae_compProd rn,eq] with z hz e
  rw [e,Kernel.withDensity_apply _ (by fun_prop)]
  exact (withDensity_mono (show κ.rnDeriv η z ≤ᵐ[η z] 1 from hz)).trans_eq
    withDensity_one
end Contact
end CutOverlaps.History.Junction
end

/-! A common choice of edges for finitely many word predicates. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}

variable {I : Type*} [Fintype I]

omit [Countable A] [MeasurableSingletonClass A] in
theorem select_finite {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {G : Set X} {D : I → Set X} (cost : ν.real Gᶜ ≤ 1/4)
    (low : ∀ i, ν.real (D i) ≤ 1/(4*(Fintype.card I+1:ℝ))) :
    ∃ x ∈ G, ∀ i, x ∉ D i := by
  let a : ℝ := 1/(4*(Fintype.card I+1:ℝ))
  have pa : 0 < a := by unfold a; positivity
  by_contra! no
  have sub : univ ⊆ Gᶜ ∪ ⋃ i, D i := by
    intro x _
    by_cases h : x ∈ G
    · exact Or.inr (mem_iUnion.mpr (no x h))
    exact Or.inl h
  have e := (measureReal_mono (μ := ν) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add cost ((measureReal_iUnion_fintype_le D).trans
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => low i)))))
  rw [probReal_univ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  have eq : 4*((Fintype.card I:ℝ)+1)*a = 1 := by unfold a;field_simp
  change 1 ≤ 1/4+(Fintype.card I:ℝ)*a at e
  nlinarith only [e,eq,pa]

theorem finite_square (p : Law A) (r : ℕ) :
    ∃ F : Finset (Word A r), (endsLaw p r).real {e | e.1 ∈ F ∧ e.2 ∈ F}ᶜ ≤ 1/4 := by
  obtain ⟨G,z⟩ := finite_values (μ := endsLaw p r) measurable_id
    (by norm_num : (0:ℝ) < 1/4)
  refine ⟨G.image Prod.fst ∪ G.image Prod.snd,le_trans (measureReal_mono ?_) z⟩
  intro e he hg
  exact he ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)⟩
end Contact
end CutOverlaps.History.Junction
end

/-! A rectangle-free common piece is a scaled product law restricted to a measurable set. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {D : Set (Z × X)} {c : ℝ}

def slice (D : Set (Z × X)) (c : ℝ) (z : Z) (x : X) :=
  D.indicator (fun _ => ENNReal.ofReal c) (z,x)

theorem slice_m (m : MeasurableSet D) (c : ℝ) : Measurable (Function.uncurry (slice D c)) :=
  (measurable_const (a := ENNReal.ofReal c)).indicator m

def strip (ν : Measure X) [IsFiniteMeasure ν] (D : Set (Z × X)) (c : ℝ) :=
  (Kernel.const Z ν).withDensity (slice D c)

instance strip_finite (ν : Measure X) [IsFiniteMeasure ν] :
    IsFiniteKernel (strip ν D c) := by
  apply Kernel.isFiniteKernel_withDensity_of_bounded (B := ENNReal.ofReal c) _ ENNReal.ofReal_ne_top
  intro z x
  by_cases h : (z,x) ∈ D <;> simp [slice,h]

theorem strip_comp (ν : Measure X) [IsFiniteMeasure ν] (μ : Measure Z)
    [IsFiniteMeasure μ] (m : MeasurableSet D) (c : ℝ) :
    μ ⊗ₘ strip ν D c = ENNReal.ofReal c • (μ.prod ν).restrict D := by
  letI : IsFiniteKernel ((Kernel.const Z ν).withDensity (slice D c)) := strip_finite ν
  rw [strip,Measure.compProd_withDensity (κ := Kernel.const Z ν) (slice_m m c),Measure.compProd_const]
  exact (withDensity_indicator m _).trans (withDensity_const _)

theorem strip_le (ν : Measure X) [IsFiniteMeasure ν] (m : MeasurableSet D) (c : ℝ)
    (z : Z) : strip ν D c z ≤ ENNReal.ofReal c • ν := by
  rw [strip,Kernel.withDensity_apply _ (slice_m m c),Kernel.const_apply,←withDensity_const]
  apply withDensity_mono
  refine Eventually.of_forall fun x => ?_
  change slice D c z x ≤ ENNReal.ofReal c
  by_cases h : (z,x) ∈ D <;> simp [slice,h]
end Contact
end CutOverlaps.History.Junction
end

/-! A common finite boundary makes the exterior laws of several chosen words close, even when their lengths differ. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}

variable {I : Type*} [Fintype I] [Nonempty I]

theorem meet (P : I → List A → Prop) (hp : ∀ i, Layer.Lands p (P i))
    (pd : 0 < δ) :
    ∃ (r : ℕ) (e : Word A r × Word A r) (ε : ℝ) (s : Seam p r ε),
      ∀ i, ∃ (n : ℕ) (v : Word A n), P i (List.ofFn v) ∧ 0 < mass p v ∧
        ∀ H, MeasurableSet H → |outside p v H - s.model e.1 e.2 H| ≤ δ := by
  choose c pos hit using hp
  obtain ⟨j,_,minj⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  let t : ℝ := 1/(4*(Fintype.card I+1:ℝ))
  have pt : 0 < t := by unfold t;positivity
  let ε := c j * t * δ / 4
  have pe : 0 < ε := by have := pos j;unfold ε;positivity
  obtain ⟨r,⟨s⟩⟩ := (seams p pe).exists
  obtain ⟨F,cost⟩ := finite_square p r
  choose n le _ ok using fun i => hit i r r F
  choose V small good using fun i => s.good_band (le i) pd
  let D := fun i => {e | e.1 ∈ F ∧ e.2 ∈ F ∧ ¬valid p (le i) (P i) (V i) e}
  have low (i) : (endsLaw p r).real (D i) ≤ t := by
    apply le_of_mul_le_mul_left _ (pos i)
    apply (missed p (le i) (P i) (V i) F (ok i)).trans
    rw [Layer.source,map_measureReal_apply (measurable_block _ _)
      (Layer.measurable _)]
    apply (small i).trans
    have eq : (ε+ε)/δ + (ε+ε)/δ = c j * t := by
      unfold ε;field_simp;ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right (minj i (Finset.mem_univ _)) pt.le
  obtain ⟨e,he,h⟩ := select_finite (endsLaw p r) (D := D) cost low
  refine ⟨r,e,ε,s,fun i => ?_⟩
  have a : valid p (le i) (P i) (V i) e := by
    by_contra no
    exact h i ⟨he.1,he.2,no⟩
  obtain ⟨v,hv,pv,edge,pred⟩ := a
  refine ⟨n i,v,pred,pv,?_⟩
  have b : rightEdge (le i) v = e.2 := by
    rw [←edge]
    funext u
    simp only [rightEdge,Layer.edge]
    congr 2
    omega
  have l : leftEdge (le i) v = e.1 := congrArg Prod.fst edge
  simpa only [Seam.residual,b,l] using good i v hv
end Contact
end CutOverlaps.History.Junction
end

/-! A positive set of kernel rows can be normalized at a common cost. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]

theorem large {μ : Measure Z} [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel Z X) [IsFiniteKernel κ] (pos : 0 < (μ ⊗ₘ κ) univ) :
    ∃ D : Set Z, ∃ t : ℝ, MeasurableSet D ∧ 0 < μ.real D ∧ 0 < t ∧
      ∀ z ∈ D, ENNReal.ofReal t ≤ κ z univ := by
  let a := (μ ⊗ₘ κ).real univ
  have pa : 0 < a := ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  have h := κ.measurable_coe MeasurableSet.univ
  let D := {z | ENNReal.ofReal (a/2) < κ z univ}
  have m : MeasurableSet D := measurableSet_lt measurable_const h
  refine ⟨D,a/2,m,?_,half_pos pa,fun _ b => le_of_lt b⟩
  by_contra! no
  have hz := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm no measureReal_nonneg)
  have low : (fun z => κ z univ) ≤ᵐ[μ] fun _ => ENNReal.ofReal (a/2) := by
    filter_upwards [ae_iff.mpr (show μ {z | ¬ κ z univ ≤ ENNReal.ofReal (a/2)} = 0 by
      simpa only [not_le] using hz)] with z b using b
  have b := lintegral_mono_ae low
  have e : (μ ⊗ₘ κ) univ ≤ ENNReal.ofReal (a/2) := by
    rw [Measure.compProd_apply MeasurableSet.univ]
    simpa using b
  have d : a ≤ a/2 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top e).trans_eq
    (ENNReal.toReal_ofReal (half_pos pa).le)
  linarith

theorem rescale {ν σ : Measure X} [IsFiniteMeasure ν] {t c : ℝ} (pt : 0 < t)
    (pos : ENNReal.ofReal t ≤ ν univ) (le : ν ≤ ENNReal.ofReal c • σ) :
    ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧ ρ ≤ ENNReal.ofReal (c/t) • σ ∧
      ENNReal.ofReal t • ρ ≤ ν := by
  have a := (ENNReal.ofReal_pos.mpr pt).trans_le pos
  have b := measure_ne_top ν univ
  refine ⟨(ν univ)⁻¹ • ν,⟨?_⟩,?_,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel a.ne' b]
  · intro S
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      ENNReal.ofReal_div_of_pos pt,div_eq_mul_inv,mul_comm (ENNReal.ofReal c),mul_assoc]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr pos) (le S)
  intro S
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,←mul_assoc]
  apply mul_le_of_le_one_left'
  exact (mul_le_mul_left pos _).trans_eq (ENNReal.mul_inv_cancel a.ne' b)
end Contact
end CutOverlaps.History.Junction
end

/-! Finite families close to a bounded reference have a nonzero common part. No uniform density lower bound is assumed initially. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge

variable {X I : Type*} [MeasurableSpace X] [Fintype I] [Nonempty I]

def slack (I : Type*) [Fintype I] : ℝ := 1/(8*((Fintype.card I:ℝ)+1))

theorem slack_pos (I : Type*) [Fintype I] : 0 < slack I := by
  unfold slack; positivity

theorem cut (ν : Measure X) [IsProbabilityMeasure ν] (Q : Measure X) [IsFiniteMeasure Q]
    (c : ℝ) (pc : 0 < c) :
    ∃ D, MeasurableSet D ∧ ENNReal.ofReal c • ν.restrict D ≤ Q ∧ Q.real Dᶜ ≤ c := by
  letI : IsFiniteMeasure (ENNReal.ofReal c • ν) := ⟨by simp⟩
  obtain ⟨D,m,h,l⟩ := hahn_decomposition Q (ENNReal.ofReal c • ν)
  refine ⟨D,m,Measure.le_iff.mpr ?_,?_⟩
  · intro t mt
    rw [Measure.smul_apply,Measure.restrict_apply mt]
    exact (h _ (mt.inter m) inter_subset_right).trans (measure_mono inter_subset_left)
  have b := (l Dᶜ m.compl Subset.rfl).trans (measure_mono (subset_univ Dᶜ))
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at b
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans_eq (ENNReal.toReal_ofReal pc.le)

theorem nonzero (ν : Measure X) [IsProbabilityMeasure ν] (Q : I → Measure X)
    [∀ i, IsFiniteMeasure (Q i)] (p : ∀ i, 0 < (Q i).real univ)
    (M : Set X → ℝ) {C : ℝ}
    (bdd : ∀ B, MeasurableSet B → M B ≤ C * ν.real B)
    (fit : ∀ i B, MeasurableSet B → |(Q i).real B / (Q i).real univ - M B| ≤ slack I) :
    ∃ (D : Set X) (c : ℝ), MeasurableSet D ∧ 0 < ν.real D ∧ 0 < c ∧
      ∀ i, ENNReal.ofReal c • ν.restrict D ≤ Q i := by
  obtain ⟨j,_,low⟩ := Finset.exists_min_image Finset.univ (fun i => (Q i).real univ)
    Finset.univ_nonempty
  let c := slack I * (Q j).real univ
  have pc := mul_pos (slack_pos I) (p j)
  choose D m ok small using fun i => cut ν (Q i) c pc
  let T := ⋂ i, D i
  have mt : MeasurableSet T := MeasurableSet.iInter m
  refine ⟨T,c,mt,?_,pc,fun i => le_trans ?_ (ok i)⟩
  · have b (i) : (Q j).real (D i)ᶜ ≤ (3 * slack I) * (Q j).real univ := by
      have q : (Q i).real (D i)ᶜ / (Q i).real univ ≤ slack I :=
        (div_le_iff₀ (p i)).mpr ((small i).trans
          (mul_le_mul_of_nonneg_left (low i (Finset.mem_univ _)) (slack_pos I).le))
      rw [←div_le_iff₀ (p j)]
      linarith only [q,(abs_le.mp (fit i _ (m i).compl)).1,
        (abs_le.mp (fit j _ (m i).compl)).2]
    have bound := (measureReal_iUnion_fintype_le (μ := Q j) fun i => (D i)ᶜ).trans
      (Finset.sum_le_sum fun i _ => b i)
    rw [←compl_iInter,measureReal_compl mt,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul] at bound
    by_contra! no
    have zero := le_antisymm no measureReal_nonneg
    have e := bdd _ mt
    rw [zero,mul_zero] at e
    have a := (div_le_iff₀ (p j)).mp (show (Q j).real T / (Q j).real univ ≤ slack I by
      linarith only [e,(abs_le.mp (fit j _ mt)).2])
    have eq : 8*((Fintype.card I:ℝ)+1)*slack I = 1 := by unfold slack;field_simp
    change (Q j).real univ - (Q j).real T ≤ _ at bound
    linarith only [bound,a,pc,p j,congrArg (· * (Q j).real univ) eq]
  intro B
  rw [Measure.smul_apply,Measure.smul_apply]
  exact mul_le_mul_right (Measure.restrict_mono (iInter_subset D i) (le_refl ν) B) _
end Contact
end CutOverlaps.History.Junction
end

/-! Choose finitely many admissible words with one common piece on independent pasts and points. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

variable {I : Type*} [Fintype I] [Nonempty I]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem joint_piece (S : Similarities A E) (P : I → List A → Prop)
    (hp : ∀ i, Layer.Lands p (P i)) :
    ∃ (n : I → ℕ) (v : ∀ i, Word A (n i)) (D : Set (Stream A × E)) (c : ℝ),
      MeasurableSet D ∧ 0 < (p.pasts.prod (S.measure p)).real D ∧ 0 < c ∧
      (∀ i, P i (List.ofFn (v i))) ∧
      ∀ i, ENNReal.ofReal c • (p.pasts.prod (S.measure p)).restrict D ≤ observe p S (v i) := by
  obtain ⟨r,e,ε,s,ok⟩ := meet P hp (slack_pos I)
  choose n v a b h using ok
  let M := fun B => s.model e.1 e.2 (feature S ⁻¹' B)
  have le (B) (m : MeasurableSet B) :
      M B ≤ s.M^2 * (p.pasts.prod (S.measure p)).real B := by
    rw [← product_read,map_measureReal_apply (feature_m _) m]
    exact s.model_le e.1 e.2 (feature_m S m)
  have pos (i) : 0 < (observe p S (v i)).real univ := by rw [observe_mass];exact b i
  have fit i (B) (m : MeasurableSet B) :
      |(observe p S (v i)).real B / (observe p S (v i)).real univ - M B| ≤ slack I := by
    rw [observe_read _ _ _ m]
    exact h i _ (feature_m S m)
  obtain ⟨D,c,m,pd,pc,go⟩ := nonzero _ (fun i => observe p S (v i)) pos M le fit
  exact ⟨n,v,D,c,m,pd,pc,a,go⟩
end Contact
end CutOverlaps.History.Junction
end

/-! Write the rotations of the original similarities in any orthonormal coordinates. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open scoped RealInnerProductSpace
variable {K : Type*} [Fintype K]

def marker (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (i : A) : RatioMark K where
  act := ((e.symm.toLinearEquiv.trans (S.f i).linear).trans
    e.toLinearEquiv).toAddEquiv.toAddMonoidHom
  ratio := S.ρ i
  pos := S.pos i
  small := (S.small i).le
  metric x y := by
    change dist (e ((S.f i).linear (e.symm x))) (e ((S.f i).linear (e.symm y))) = _
    rw [e.isometry.dist_eq,dist_eq_norm,←map_sub]
    have h := S.word_norm [i] (e.symm x - e.symm y)
    change ‖(S.f i).linear (e.symm x - e.symm y)‖ = S.ρ i * 1 * _ at h
    rw [h,mul_one,←dist_eq_norm,e.symm.isometry.dist_eq]

omit [Countable A] [MeasurableSingletonClass A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem reverse_letter (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (i : A) (x : E) :
    e (S.unturn [i] x) = ((marker S e i).unitaryPart)⁻¹ (e x) := by
  let R := marker S e i
  apply R.unitaryPart.injective
  change R.unitaryPart (e (S.unturn [i] x)) = R.unitaryPart (R.unitaryPart.symm (e x))
  rw [R.unitaryPart.apply_symm_apply]
  apply smul_right_injective (Space K) R.pos.ne'
  change R.ratio • R.unitaryPart (e (S.unturn [i] x)) = R.ratio • e x
  rw [←R.act_unitary]
  change e ((S.f i).linear (e.symm (e (S.unturn [i] x)))) = (S.ρ i) • e x
  rw [e.symm_apply_apply]
  change e ((S.f i).linear ((S.ρ i * 1) • (S.f i).linear.symm x)) = _
  rw [mul_one,map_smul,LinearEquiv.apply_symm_apply,map_smul]

omit [Countable A] [MeasurableSingletonClass A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem reverse_word (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K)
    (w : List A) (x : E) :
    e (S.unturn w x) = (Shuffle.rotation (marker S e) w)⁻¹ (e x) := by
  induction w generalizing x with
  | nil => rw [S.unturn_nil]; rfl
  | cons i w ih =>
    rw [show i::w = [i] ++ w by rfl,Shuffle.append,mul_inv_rev,S.unturn_more,ih,
      reverse_letter,show Shuffle.rotation (marker S e) [i] = (marker S e i).unitaryPart
        by simp [Shuffle.rotation]]
    rfl
end Contact
end CutOverlaps.History.Junction
end

/-! Restoring the omitted word to a coded tail gives a sublaw of the actual past and point. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

variable [Nonempty A]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem actual (p : Law A) (S : Similarities A E) :
    p.pasts ⊗ₘ (p.fresh.map S.Y) = p.μ.map (feature S) := by
  rw [Measure.compProd_map S.measurable,Law.pasts,Law.fresh,Slice.posterior,
    compProd_map_condDistrib measurable_id.aemeasurable,
    Measure.map_map (measurable_id.prodMap S.measurable) (past_m.prodMk measurable_id)]
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] [Countable A]
    [MeasurableSingletonClass A] in
theorem accurate (S : Similarities A E) (v : Word A n)
    {x : Path A} (e : block 0 n x = v) :
    Prod.map id (points S.f (List.ofFn v)) (feature S (exterior n x)) = feature S x := by
  rw [exterior,splice_read]
  refine Prod.ext rfl ?_
  change points S.f _ (S.Y (shift n x)) = S.Y x
  have h : List.ofFn v = chunk n x := by
    rw [←e,chunk]
    apply congrArg List.ofFn
    funext i
    simp [MobiusOverlaps.Cuts.block]
  rw [h,←S.code.iterate]

omit [FiniteDimensional ℝ E] [Nonempty A] [Countable A] in
theorem restore (p : Law A) (S : Similarities A E) (v : Word A n) :
    (observe p S v).map (Prod.map id (points S.f (List.ofFn v))) ≤ p.μ.map (feature S) := by
  rw [observe,Measure.map_map (measurable_id.prodMap (S.word_map_m _))
    ((feature_m S).comp (exterior_m _))]
  apply le_trans _ (Measure.map_mono (Measure.restrict_le_self
    (s := {x | block 0 n x = v}) (μ := p.μ)) (feature_m S))
  apply le_of_eq
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (letters_m v)] with x hx
  exact accurate S v hx

theorem below (p : Law A) (S : Similarities A E) (v : Word A n)
    {κ : ProbabilityTheory.Kernel (Stream A) E} [IsFiniteKernel κ]
    (h : p.pasts ⊗ₘ κ ≤ observe p S v) :
    ∀ᵐ z ∂p.pasts, (κ z).map (points S.f (List.ofFn v)) ≤ S.pointLaw p z := by
  have a : p.pasts ⊗ₘ κ.map (points S.f (List.ofFn v)) ≤ p.pasts ⊗ₘ p.fresh.map S.Y := by
    rw [actual,Measure.compProd_map (S.word_map_m _)]
    exact (Measure.map_mono h (measurable_id.prodMap (S.word_map_m _))).trans (restore p S v)
  filter_upwards [dominated_rows a] with z hz
  rwa [Kernel.map_apply _ (S.word_map_m _),Kernel.map_apply _ S.measurable] at hz
end Contact
end CutOverlaps.History.Junction
end

/-! On a positive set of pasts one law works for every prescribed word test. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

variable [Nonempty A] {I : Type*} [Fintype I] [Nonempty I]

theorem extract (S : Similarities A E) (P : I → List A → Prop)
    (hp : ∀ i, Layer.Lands p (P i)) :
    ∃ (w : I → List A) (D : Set (Stream A)) (t C : ℝ),
      MeasurableSet D ∧ 0 < p.pasts.real D ∧ 0 < t ∧ 0 < C ∧ (∀ i, P i (w i)) ∧
      ∀ᵐ z ∂p.pasts, z ∈ D →
        ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν ≤ ENNReal.ofReal C • S.measure p ∧
          ∀ i, ENNReal.ofReal t • ν.map (points S.f (w i)) ≤ S.pointLaw p z := by
  obtain ⟨n,v,G,c,m,pg,pc,a,b⟩ := joint_piece S P hp
  let κ := strip (S.measure p) G c
  have e := strip_comp (S.measure p) p.pasts m c
  have pos : 0 < (p.pasts ⊗ₘ κ) univ := by
    rw [e,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr pc).ne' (by
      intro zero; simp [measureReal_def,zero] at pg)
  obtain ⟨D,t,md,pd,pt,size⟩ := large κ pos
  refine ⟨fun i => List.ofFn (v i),D,t,c/t,md,pd,pt,div_pos pc pt,a,?_⟩
  have le : ∀ᵐ z ∂p.pasts, ∀ i, (κ z).map (points S.f (List.ofFn (v i))) ≤ S.pointLaw p z :=
    ae_all_iff.mpr fun i => below p S (v i) (e.le.trans (b i))
  filter_upwards [le] with z hz h
  obtain ⟨ν,pν,upper,lower⟩ := rescale pt (size z h) (strip_le (S.measure p) m c z)
  refine ⟨ν,pν,upper,fun i => ?_⟩
  rw [←Measure.map_smul]
  exact (Measure.map_mono lower (S.word_map_m _)).trans (hz i)
end Contact
end CutOverlaps.History.Junction
end

/-! A common reference law on a positive set of pasts for any finite list of rotation targets. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Contact
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open scoped RealInnerProductSpace
variable {K : Type*} [Fintype K]

omit [Countable A] [MeasurableSingletonClass A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem operator {e : E ≃ₗᵢ[ℝ] Space K} {a b : List A}
    (h : visit (marker S e) (Shuffle.rotation (marker S e) a) ε b) (x : E) (hx : ‖x‖ ≤ 1) :
    dist (S.unturn b x) (S.unturn a x) ≤ ε := by
  rw [←e.isometry.dist_eq,reverse_word,reverse_word,dist_eq_norm]
  refine (Rotor.gap_eval _ _ _).trans ?_
  rw [←dist_gap,CompactTurn.inverse,dist_comm,e.norm_map]
  exact (mul_le_of_le_one_right dist_nonneg hx).trans (le_of_lt h)

end Contact
open CutOverlaps.Dictionary.MetricCode
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {r n m : ℕ} {ε δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

variable [Nonempty A]

theorem IntegrableWords.pieces (d : IntegrableWords p S) : S.CommonPieces p := by
  intro L ε pe
  let e := (stdOrthonormalBasis ℝ E).repr
  let s := Contact.marker S e
  let I := insert [] L
  letI : Nonempty I := ⟨⟨[],Finset.mem_insert_self _ _⟩⟩
  let P := fun i : I => Bridge.visit s (Shuffle.rotation s i.val) ε
  have land (i : I) : Layer.Lands p (P i) :=
    Bridge.lands d.trivial d.positive (Shuffle.rotation_mem s i.val) pe
  obtain ⟨w,D,t,C,m,a,b,c,near,le⟩ := Contact.extract S P land
  let u := fun v => if h : v ∈ I then w ⟨v,h⟩ else []
  have eq (v) (hv : v ∈ L) :
      u v = w ⟨v,Finset.mem_insert_of_mem hv⟩ := dif_pos (Finset.mem_insert_of_mem hv)
  refine ⟨u,D,t,C,m,a,b,c,?_,?_⟩
  · intro v hv x hx
    rw [eq v hv]
    exact Contact.operator (near _) x hx
  filter_upwards [le] with z hz h
  obtain ⟨ν,bν,hν,all⟩ := hz h
  refine ⟨ν,bν,hν,fun v hv => ?_⟩
  rw [eq v hv]
  exact all _

end CutOverlaps.History.Junction
end
