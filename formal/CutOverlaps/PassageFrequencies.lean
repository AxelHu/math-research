import CutOverlaps.JunctionCarrier
import CutOverlaps.JunctionCutTensors
import CutOverlaps.JunctionPacking
import CutOverlaps.JunctionPropagation
import CutOverlaps.JunctionSelection
import CutOverlaps.RotationPosterior
import CutOverlaps.RotationProducts
import CutOverlaps.RotationRepresentations
import MobiusOverlaps.InsertWord

/-! Uniform density comparison makes the integrated posterior
arbitrarily close to the original finite law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Whirl
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

open Pollen
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {ε : ℝ}

theorem charge (h : Tight μ s q p) (pe : 0 < ε)
    (close : ∀ y, |broad μ s q p y - 1| ≤ ε) (i : I) :
    adjust μ s q p i ≤ (1+2*ε)*q i := by
  have ia : Integrable (fun x => ((1+2*ε)*q i) * double μ s (p i) x) μ :=
    integ μ (continuous_const.mul (double_density μ _ _).cont)
  refine (integral_mono (integ μ (h.continuous i)) ia ?_).trans_eq ?_
  · intro x
    change Pollen.posterior μ s q p x i ≤ ((1+2*ε)*q i) * double μ s (p i) x
    rw [Pollen.posterior,div_le_iff₀ (h.pos x)]
    have nn := mul_nonneg (h.prob.1 i) ((double_density μ s (p i)).nn x)
    have big : 1 ≤ (1+2*ε) * broad μ s q p x := by
      linarith only [pe,(abs_le.mp (close x)).1,mul_le_mul_of_nonneg_left (h.lower x) pe.le]
    linarith only [mul_le_mul_of_nonneg_right big nn]
  rw [integral_const_mul,(double_density μ _ _).mean,mul_one]

theorem posterior_mean (h : Tight μ s q p) (pe : 0 < ε)
    (close : ∀ y, |broad μ s q p y - 1| ≤ ε)
    (F : I → ℝ) (hf : ∀ i, F i ∈ Icc (0:ℝ) 1) :
    (∫ x, Offer.mean (Pollen.posterior μ s q p x) F ∂μ) ≤ Offer.mean q F + 2*ε := by
  have upper : Offer.mean q F ≤ 1 := h.prob.mean_le fun i _ => (hf i).2
  apply le_trans _ (show (1+2*ε)*Offer.mean q F ≤ Offer.mean q F + 2*ε by
    linarith only [mul_le_mul_of_nonneg_left upper pe.le])
  unfold Offer.mean
  rw [integral_finset_sum _ (fun i _ => (integ μ (h.continuous i)).mul_const (F i)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_mul_const,←mul_assoc (1+2*ε)]
  exact mul_le_mul_of_nonneg_right (charge h pe close i) (hf i).1

end Whirl
end CutOverlaps.Dictionary.MetricCode
end

/-! Reading a product over a finite carrier as a finite mean,
even when the ambient word alphabet is countably infinite. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}

open Layer

theorem finite_mean {X I : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I]
    {ν : Measure X} [IsProbabilityMeasure ν] {a : I → ℝ}
    (law : Offer.law a) (f : I → X) (inj : Function.Injective f)
    (e : ∀ i, ν.real {f i} = a i) (F : X → ℝ) :
    Offer.mean a (F ∘ f) = ∫ x, F x ∂ν := by
  haveI := law.prob
  have mf : Measurable f := measurable_of_finite _
  haveI := Measure.isProbabilityMeasure_map (μ := Offer.measure a) mf.aemeasurable
  have le : (Offer.measure a).map f ≤ ν := by
    apply by_atoms
    intro x
    rw [Measure.map_apply mf (measurableSet_singleton _)]
    by_cases h : x ∈ range f
    · obtain ⟨i,rfl⟩ := h
      rw [show f ⁻¹' {f i} = {i} from by ext j; exact inj.eq_iff,
        Offer.single,←e,ofReal_measureReal]
    rw [show f ⁻¹' {x} = ∅ from by ext i; simp; exact fun e => h ⟨i,e⟩,measure_empty]
    exact zero_le _
  have h := Measure.eq_of_le_of_measure_univ_eq le (by simp)
  rw [←h,integral_map mf.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  exact (law.integral _).symm

def paste (S : Finset (Word A n)) (x : Fin k → S) : Word A (k*n) :=
  Layer.join (Subtype.val ∘ x)

theorem product_mean {q : Fin k → Measure (Word A n)} [∀ i, IsProbabilityMeasure (q i)]
    {S : Finset (Word A n)} (z : ∀ i, q i (↑S : Set _)ᶜ = 0)
    (F : Word A (k*n) → ℝ) :
    Offer.mean (Offer.product (fun i => atoms S (q i))) (F ∘ paste S) =
      ∫ x, F (Layer.join x) ∂Measure.pi q := by
  have law := Offer.product_law fun i => atoms_law (z i)
  have inj : Function.Injective (paste S (k := k)) := by
    intro x y eq
    have e := Layer.join_inj eq
    exact funext fun i => Subtype.ext (congrFun e i)
  have mf : Measurable (Layer.join (A := A) (n := n) (k := k)) := measurable_of_countable _
  haveI := Measure.isProbabilityMeasure_map (μ := Measure.pi q) mf.aemeasurable
  rw [finite_mean law _ inj (fun i => Bridge.assembled_atom q i) F,
    integral_map mf.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

end CutOverlaps.History.Junction.Whirl
end

/-! Uniform control of the entire exterior on all but a small set
of original words. Words agreeing on the collar have almost identical
conditional exterior laws, even for tests that depend on both words. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open Layer Bridge

theorem averaged {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f g H : X → ℝ} {c : ℝ} (fi : Integrable f ν) (gi : Integrable g ν) (hi : Integrable H ν)
    (e : ∀ᵐ x ∂ν, |f x - g x| ≤ c + H x) :
    |(∫ x, f x ∂ν) - ∫ x, g x ∂ν| ≤ c + ∫ x, H x ∂ν := by
  rw [←integral_sub fi gi]
  apply (abs_integral_le_integral_abs).trans
  apply (integral_mono_ae (fi.sub gi).abs ((integrable_const c).add hi) e).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const c) hi,integral_const,probReal_univ,one_smul]

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
variable {ε : ℝ}

theorem band (h : r ≤ n) (pe : 0 < ε) (s : Seam p r (ε^2/4)) :
    ∃ V : Set (Word A n), p.μ.real (block 0 n ⁻¹' Vᶜ) ≤ ε ∧
      ∀ u v, edge h u = edge h v → ∀ H, MeasurableSet H →
        |outside p u H - outside p v H| ≤ 2*ε + test Vᶜ u + test Vᶜ v := by
  obtain ⟨V,cost,ok⟩ := s.good_band h pe
  refine ⟨V,cost.trans_eq (by field_simp; ring),fun u v same H m => ?_⟩
  have l : leftEdge h u = leftEdge h v := congrArg Prod.fst same
  have right (w : Word A n) : rightEdge h w = (edge h w).2 := by
    funext i
    unfold rightEdge edge
    simp [Nat.add_comm]
  have ru : rightEdge h u = rightEdge h v := by rw [right,right,same]
  by_cases a : u ∈ V
  · by_cases b : v ∈ V
    · have e := ok u a H m
      have e' := ok v b H m
      rw [Seam.residual,l,ru] at e
      rw [Seam.residual] at e'
      simp only [test,indicator_of_notMem (notMem_compl_iff.mpr a),
        indicator_of_notMem (notMem_compl_iff.mpr b),add_zero]
      rw [abs_le] at e e' ⊢
      constructor <;> linarith only [e.1,e.2,e'.1,e'.2]
    simp only [test,indicator_of_mem (mem_compl b),Pi.one_apply]
    have no := (unit_test Vᶜ u).1
    unfold test at no
    have x := outside_range p u H
    have y := outside_range p v H
    rw [abs_le]
    constructor <;> linarith only [x.1,x.2,y.1,y.2,pe,no]
  simp only [test,indicator_of_mem (mem_compl a),Pi.one_apply]
  have no := (unit_test Vᶜ v).1
  unfold test at no
  have x := outside_range p u H
  have y := outside_range p v H
  rw [abs_le]
  constructor <;> linarith only [x.1,x.2,y.1,y.2,pe,no]

end CutOverlaps.History.Junction.Whirl
end

/-! Letter multiplicities live on the support of each component,
independently of its rotation label. They survive restriction of a
product even when some input or output words have zero source mass. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}

def Counts (q : Measure (Word A n)) :=
  ∀ x, q {x} ≠ 0 → ∀ y, q {y} ≠ 0 → (List.ofFn x).Perm (List.ofFn y)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem orders (w : Fin k → List A) (σ τ : Equiv.Perm (Fin k)) :
    (List.ofFn (w ∘ σ)).flatten.Perm (List.ofFn (w ∘ τ)).flatten :=
  ((σ.ofFn_comp_perm w).trans (τ.ofFn_comp_perm w).symm).flatten

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem joined {x y : Fin k → Word A n}
    (h : ∀ i, (List.ofFn (x i)).Perm (List.ofFn (y i))) :
    (List.ofFn (Layer.join x)).Perm (List.ofFn (Layer.join y)) := by
  rw [Bridge.list_join,Bridge.list_join]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatMap_cons,List.flatMap_cons]
    exact (h 0).append (ih (fun i => h i.succ))

omit [Countable A] in
theorem Counts.dirac (x : Word A n) : Counts (Measure.dirac x) := by
  intro u hu v hv
  have a : x = u := by by_contra h; exact hu (by simp [h])
  have b : x = v := by by_contra h; exact hv (by simp [h])
  rw [←a,←b]

theorem Counts.merge {q : Fin k → Measure (Word A n)} [∀ i, IsProbabilityMeasure (q i)]
    (h : ∀ i, Counts (q i)) {v : Measure (Word A (k*n))}
    (le : v ≤ (2:ℝ≥0∞) • (Measure.pi q).map Layer.join) : Counts v := by
  intro u hu w hw
  obtain ⟨x,hx,rfl⟩ := Layer.map_live (Layer.dominated_live le hu)
  obtain ⟨y,hy,rfl⟩ := Layer.map_live (Layer.dominated_live le hw)
  exact joined fun i => h i _ (Layer.pi_live q hx i) _ (Layer.pi_live q hy i)

open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {u t : ℝ}

def both (μ : Measure (CompactTurn.kernel s)) (u : ℝ) : Layer.Property A :=
  fun n q => Bridge.spreadWords μ u n q ∧ Counts q

theorem advance [PreconnectedSpace (CompactTurn.kernel s)] (good : Pool.Good μ u t) :
    Layer.Advances (both μ u) (both μ t) 20 := by
  intro n k pn pk q V fin sp other many v hv le
  haveI : ∀ i, IsProbabilityMeasure (q i) := fun i => (fin i).1
  refine ⟨Bridge.advance_words good pn pk q V fin (fun i hi => (sp i hi).1)
    other many v hv le,Counts.merge ?_ le⟩
  intro i
  by_cases hi : i ∈ V
  · exact (sp i hi).2
  obtain ⟨x,e⟩ := other i hi
  rw [e]
  exact Counts.dirac _

end CutOverlaps.History.Junction.Whirl
end

/-! The gain exponent is fixed first. Choosing a single joint law
per length may therefore be done by an ordinary diagonal selection,
without any uniformity in the threshold for a fixed target cost. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl

theorem diagonal {X : ℕ → Type*} (base : ∀ i, X i)
    (P : ∀ i, X i → ℝ → Prop)
    (mono : ∀ i x a b, a ≤ b → P i x a → P i x b)
    (all : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∃ x, P i x ε) :
    ∃ f : ∀ i, X i, ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, P i (f i) ε := by
  let a (k : ℕ) := (1/2:ℝ)^k
  let Q (i k : ℕ) := ∃ x, P i x (a k)
  let j i := Nat.findGreatest (Q i) i
  have sel (i : ℕ) : ∃ x, Q i (j i) → P i x (a (j i)) := by
    by_cases h : Q i (j i)
    · obtain ⟨x,b⟩ := h
      exact ⟨x,fun _ => b⟩
    exact ⟨base i,fun e => (h e).elim⟩
  choose f hf using sel
  refine ⟨f,fun ε pe => ?_⟩
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨k,small⟩ := (h.eventually_lt_const pe).exists
  filter_upwards [eventually_ge_atTop k,all (a k) (by unfold a; positivity)] with i hi ok
  have eq : Q i k := ok
  have hk : k ≤ j i := Nat.le_findGreatest hi eq
  have valid : Q i (j i) := Nat.findGreatest_spec hi eq
  have bound : a (j i) ≤ ε :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk).trans small.le
  exact mono i (f i) (a (j i)) ε bound (hf i valid)

end CutOverlaps.History.Junction.Whirl
end

/-! A doubling estimate suffices at all dyadic radii. In particular,
the price of passing from a broad cone to a narrow one has polynomial
growth in the relative resolution. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Whirl
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

theorem dyadic_price (ratios : Ratios μ) :
    ∃ d : ℕ, ∀ j : ℕ, 2 ≤ j → ∃ D : ℝ, 0 < D ∧
      Dominance μ ((2:ℝ)^j)⁻¹ D ∧ Sieve.price D ((2:ℝ)^j)⁻¹ ≤ ((2:ℝ)^j)^d := by
  obtain ⟨a,pa,quarter⟩ := ratios (1/4) (by norm_num)
  obtain ⟨b,pb,half⟩ := ratios (1/2) (by norm_num)
  have bound (u : ℝ) (pu : 0 < u) (j : ℕ) :
      weight μ u ≤ b^j * weight μ (((2:ℝ)^j)⁻¹*u) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ b, mul_assoc, pow_succ (2:ℝ), mul_inv_rev, mul_assoc,
        ←one_div (2:ℝ)]
      exact ih.trans (mul_le_mul_of_nonneg_left (half _ (by positivity)) (by positivity))
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ)<2)
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (20*a) (by norm_num : (1:ℝ)<2)
  refine ⟨e+d+1, fun j hj => ⟨4*a*b^j,by positivity,?_,?_⟩⟩
  · intro r pr x y le
    have small : ((2:ℝ)^j)⁻¹ ≤ 1/4 := by
      rw [←one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        ((show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hj))
    have near := le.trans ((mul_le_mul_of_nonneg_right small pr.le).trans_eq
      (show 1/4*r=r/4 by ring))
    have p := weight_pos μ r
    have q := weight_pos μ (((2:ℝ)^j)⁻¹*r)
    have al : weight μ r ≤ a * weight μ (r / 4) := by
      rw [←show 1/4*r = r/4 by ring]
      exact quarter r pr
    have prod := mul_le_mul al (bound r pr j) p.le (p.le.trans al)
    rw [div_le_iff₀ q]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos p)).mp
    rw [mul_one,sq]
    apply prod.trans
    calc
      _ = a*b^j * weight μ (((2:ℝ)^j)⁻¹*r) * weight μ (r/4) := by ring
      _ ≤ a*b^j * weight μ (((2:ℝ)^j)⁻¹*r) * (4 * weight μ r ^ 2 * double μ r x y) :=
        mul_le_mul_of_nonneg_left (lower μ pr near) (by positivity)
      _ = _ := by ring
  have h2 : (2:ℝ) ≤ 2^j :=
    (show (2:ℝ) ≤ 2^1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hb : b^j ≤ ((2:ℝ)^j)^d := by
    rw [←pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ pb.le hd.le _
  have ha : 20*a ≤ ((2:ℝ)^j)^e :=
    he.le.trans (pow_le_pow_left₀ (by norm_num) h2 _)
  unfold Sieve.price
  rw [div_inv_eq_mul,pow_succ ((2:ℝ)^j),pow_add]
  calc
    _ ≤ 20*a*b^j*2^j := by
      linarith only [mul_le_mul_of_nonneg_left
        (show (1:ℝ) ≤ 2^j by linarith) (show 0 ≤ a*b^j by positivity)]
    _ ≤ _ := by gcongr

end Whirl
end CutOverlaps.Dictionary.MetricCode
end

/-! Convert operator distance to Frobenius distance, including
inversion and the zero-dimensional case. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Whirl

variable {K : Type*} [Fintype K]

def frobenius (U W : Turn K) :=
  Real.sqrt (Speed.energy (Rotor.matrix U - Rotor.matrix W))

theorem cost (U W : Turn K) :
    frobenius U W ≤ Real.sqrt (Fintype.card K) * dist U W := by
  let X := Rotor.matrix U - Rotor.matrix W
  have eq : dist U W = ‖X‖ := dist_eq_norm (Rotor.matrix U) (Rotor.matrix W)
  rw [eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  change (∑ i, ‖X (EuclideanSpace.basisFun K ℝ i)‖^2) ≤ _
  calc
    _ ≤ ∑ _i : K, ‖X‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (X.le_opNorm _).trans_eq (by rw [OrthonormalBasis.norm_eq_one,mul_one])
    _ = _ := by simp

theorem inv_metric (U W : Turn K) : dist U⁻¹ W⁻¹ = dist U W := by
  change Rotor.gap U⁻¹ W⁻¹ = Rotor.gap U W
  rw [←Rotor.left U,←Rotor.right W,mul_inv_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one]
  exact dist_comm W U

theorem inverse_cost (U W : Turn K) :
    frobenius U⁻¹ W⁻¹ ≤ Real.sqrt (Fintype.card K) * dist U W :=
  (cost _ _).trans_eq (congrArg (Real.sqrt (Fintype.card K) * ·) (inv_metric U W))

end Whirl
end CutOverlaps.Dictionary.MetricCode
end

/-! Patching a central word is a measurable operation on just
that word and the whole two-sided exterior. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open Bridge
variable {A : Type*} {n m k : ℕ}

def restore (v : Word A n) (y : Path A) :=
  replaceWord 0 v (splice 0 (y,shift (-(n:ℤ)) y))

theorem restore_exterior (v : Word A n) (x : Path A) :
    restore v (exterior n x) = replaceWord 0 v x := by
  funext j
  by_cases h : j < 0
  · simp [restore,exterior,replaceWord,splice,h,show ¬0 ≤ j by omega]
  by_cases b : j < (n:ℤ)
  · simp [restore,replaceWord,show 0 ≤ j by omega,b]
  simp [restore,exterior,replaceWord,splice,shift,h,b,show ¬j + -(n:ℤ) < 0 by omega]

theorem unchanged (x : Path A) : replaceWord 0 (block 0 n x) x = x :=
  replaced_fixed fun _ => rfl

theorem tail_fixed (v : Word A n) (x : Path A) (m : ℕ) :
    exterior (n+m) (replaceWord 0 v x) = exterior (n+m) x := by
  funext j
  by_cases h : j < 0
  · simp [exterior,replaceWord,splice,h,show ¬0 ≤ j by omega]
  simp [exterior,splice,h,shift,replaceWord,show ¬j + ((n:ℤ)+m) < n by omega]

theorem read_patch (v : Word A n) (x : Path A) (m : ℕ) :
    block 0 (n+m) (replaceWord 0 v x) = Fin.append v (block n m x) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    simp [block,replaceWord]
  | right i =>
    rw [Fin.append_right]
    simp [block,replaceWord]

def pieces (k n : ℕ) (w : Word A (k*n)) (i : Fin k) (j : Fin n) :=
  w (finProdFinEquiv (i,j))

theorem read_pieces (x : Path A) :
    pieces k n (block 0 (k*n) x) = Layer.blocks k n x := by
  rw [←Layer.blocks_join]
  ext i j
  exact Layer.join_at _ i j

theorem pieces_join (w : Word A (k*n)) : Layer.join (pieces k n w) = w := by
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact Layer.join_at _ a b

variable [MeasurableSpace A]

theorem restore_m (v : Word A n) : Measurable (restore v) :=
  (measurable_replaceWord _ _).comp ((measurable_splice _).comp
    (measurable_id.prodMk (measurable_shift _)))

theorem patch_m [MeasurableSingletonClass A] [Countable A] :
    Measurable (fun z : Path A × Word A n => replaceWord 0 z.2 z.1) :=
  measurable_from_prod_countable_left fun _ => measurable_replaceWord _ _

end CutOverlaps.History.Junction.Whirl
end

/-! Finite separation turns a response to each individual test
into a single mixed response to all tests. Positivity of the
separating functional follows from the lower orthant being open
and unbounded in every negative coordinate. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode

theorem separate {I : Type*} [Fintype I] [Nonempty I] {S : Set (I → ℝ)}
    (cv : Convex ℝ S) {δ : ℝ} (pd : 0 < δ)
    (choose : ∀ a : I → ℝ, Offer.law a → ∃ v ∈ S, Offer.mean a v ≤ δ) :
    ∃ v ∈ S, ∀ i, v i ≤ 2*δ := by
  let O := {x : I → ℝ | ∀ i, x i < 2*δ}
  have op : IsOpen O := by
    rw [show O = ⋂ i : I, {x : I → ℝ | x i < 2*δ} from by ext; simp [O]]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply _) continuous_const
  have co : Convex ℝ O := by
    intro x hx y hy a b ha hb sum i
    exact convex_Iio (𝕜 := ℝ) (2*δ) (show x i ∈ Iio (2*δ) from hx i)
      (show y i ∈ Iio (2*δ) from hy i) ha hb sum
  by_contra! fail
  have dis : Disjoint O S := Set.disjoint_left.mpr fun {_} h g => by
    obtain ⟨i,b⟩ := fail _ g
    exact b.not_ge (h i).le
  obtain ⟨f,u,low,high⟩ := geometric_hahn_banach_open co op cv dis
  let c : I → ℝ := fun _ => δ
  have dc : f c < u := low c (fun _ => by change δ < 2*δ; linarith)
  let e : I → I → ℝ := fun i => Pi.single i 1
  let w := fun i => f (e i)
  have nn (i) : 0 ≤ w i := by
    by_contra! h
    let t := (u-f c)/(-w i)
    have pt : 0 < t := div_pos (sub_pos.mpr dc) (neg_pos.mpr h)
    have inside : c - t • e i ∈ O := by
      intro j
      simp only [Pi.sub_apply,c,Pi.smul_apply,smul_eq_mul,e,Pi.single_apply]
      split_ifs <;> linarith
    have bad := low _ inside
    rw [map_sub,map_smul,smul_eq_mul] at bad
    have eq : t * (-w i) = u-f c := div_mul_cancel₀ _ (neg_ne_zero.mpr h.ne)
    change f c - t * w i < u at bad
    linarith only [bad,eq]
  have evaluate (v : I → ℝ) : f v = ∑ i, w i*v i := by
    have eq : v = ∑ i, v i • e i := by
      ext i
      simp [Finset.sum_apply,e,Pi.single_apply]
    calc
      _ = f (∑ i, v i • e i) := congrArg f eq
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,w,mul_comm]
  let M := ∑ i, w i
  rw [evaluate, show (∑ i, w i*c i) = M*δ from (Finset.sum_mul _ _ _).symm] at dc
  have pM : 0 < M := by
    by_contra! h
    obtain ⟨v,hv,_⟩ := choose _ (Offer.point_law (Classical.arbitrary I))
    have w0 (i : I) : w i = 0 := le_antisymm
      ((Finset.single_le_sum (s := Finset.univ) (fun j _ => nn j) (Finset.mem_univ i)).trans h) (nn i)
    have hu := high _ hv
    rw [evaluate] at hu
    simp only [M,w0,zero_mul,Finset.sum_const_zero] at dc hu
    exact dc.not_ge hu
  have law : Offer.law (fun i => w i / M) := by
    refine ⟨fun i => div_nonneg (nn i) pM.le,?_⟩
    rw [←Finset.sum_div]
    exact div_self pM.ne'
  obtain ⟨v,hv,h⟩ := choose _ law
  unfold Offer.mean at h
  simp only [div_mul_eq_mul_div,←Finset.sum_div] at h
  rw [div_le_iff₀ pM,←evaluate] at h
  linarith only [h,high _ hv,dc]

end CutOverlaps.History.Junction.Whirl
end

/-! The number of terminal trials is fixed before the collar and
the length. A mixing gap gives an arbitrary shortage probability. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}

open Layer

theorem shortage (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    {ε t : ℝ} (ht : 0 < t) (st : t ≤ 1) (pm : 0 < m) (pe : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ n in atTop, ∀ T : Set (Word A n),
      t ≤ (source p n).real T → p.μ.real (failure T m k) ≤ ε := by
  have pM : 0 < (m:ℝ) := Nat.cast_pos.mpr pm
  let η := ε/(2*m:ℝ)
  have pp : 0 < η := by unfold η; positivity
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr st)
    (sub_lt_self 1 ht)
  obtain ⟨d,small,pd⟩ := ((lim.eventually_lt_const pp).and (eventually_gt_atTop 0)).exists
  have dpos : 0 < (d:ℝ) := Nat.cast_pos.mpr pd
  have hd := div_pos pp dpos
  refine ⟨m*(2*d),by nlinarith,?_⟩
  filter_upwards [Bridge.beta tr pos hd] with n hn
  intro T high
  apply (short p T hn hd.le ht high d m).trans
  have e : (d:ℝ)*(η/d) = η := mul_div_cancel₀ _ dpos.ne'
  have f : (m:ℝ)*(η+η) = ε := by unfold η; field_simp; ring
  exact (mul_le_mul_of_nonneg_left (add_le_add small.le e.le) pM.le).trans_eq f

end CutOverlaps.History.Junction.Whirl
end

/-! A variable penalty enforces enough spread slots while costing
arbitrarily little. This applies to every bounded test. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open Layer
variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    {s ε : ℝ} {k l : ℕ} {q : Fin k → Measure X} {V : Finset (Fin k)}

theorem allocate (P : Measure X → Prop) (ps : 0 < s) (hs : s ≤ 1) (cap : ε ≤ 1/4)
    (prob : ∀ i, IsProbabilityMeasure (q i))
    (ready : ∀ i ∈ V, Flexible (q i) s P)
    {G : (Fin k → X) → ℝ} (h : UnitTest G)
    (many : (2:ℝ)^(l+1) * Offer.decay s ^ V.card ≤ ε) :
    ∃ (y : Fin k → Measure X) (J : Finset (Fin k)), (∀ i, FiniteLaw (y i)) ∧
      (∀ i ∈ J, P (y i)) ∧ (∀ i ∉ J, ∃ x, y i = Measure.dirac x) ∧ l ≤ J.card ∧
      (∫ w, G w ∂Measure.pi y) ≤ (∫ w, G w ∂Measure.pi q) + ε := by
  haveI := prob
  have pos : 0 < (2:ℝ)^(l+1) := by positivity
  obtain ⟨y,paid,step⟩ := selection P hs q prob h pos
  let J := Finset.univ.filter fun i => P (y i)
  have e (i : Fin k) : debit P (y i) = if i ∈ J then (1:ℝ)/2 else 1 := by
    simp [J,debit]
  simp only [e] at step
  rw [Finset.prod_ite_mem Finset.univ J (fun _ => (1:ℝ)/2),Finset.univ_inter,
    Finset.prod_const] at step
  have le := (mul_le_mul_of_nonneg_left (Layer.turns ps hs ready) pos.le).trans many
  refine ⟨y,J,fun i => (paid i).1,fun _ hi => (Finset.mem_filter.mp hi).2,?_,?_,
    (le_add_of_nonneg_right (by positivity)).trans (step.trans (add_le_add le_rfl le))⟩
  · intro i hi
    exact (paid i).2.resolve_left (fun v => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩))
  by_contra! small
  have two : (2:ℝ) ≤ 2^(l+1) * (1/2:ℝ)^J.card := by
    have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) small.le
    apply le_trans _ (mul_le_mul_of_nonneg_left b pos.le)
    rw [pow_succ',mul_assoc,←mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,mul_one]
  have nn : 0 ≤ (∫ w, G w ∂Measure.pi y) := integral_nonneg fun _ => (h _).1
  linarith only [nn,step,cap,le,two,(h.mean (Measure.pi q)).2]

theorem penalty (ps : 0 < s) (hs : s ≤ 1) (l : ℕ) (pe : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ c ≥ m, (2:ℝ)^(l+1) * Offer.decay s ^ c ≤ ε := by
  have low : 0 ≤ Offer.decay s := by unfold Offer.decay; linarith
  have high : Offer.decay s < 1 := by unfold Offer.decay; linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one low high).const_mul ((2:ℝ)^(l+1))
  rw [mul_zero] at h
  obtain ⟨m,ok⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds pe))
  exact ⟨m+1,by omega,fun c hc => ok c (by omega)⟩

end CutOverlaps.History.Junction.Whirl
end

/-! The length multiplier is chosen before the collar width. All
sufficiently wide collars are then valid at every depth. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}

open Layer

theorem scales (p : Law A) (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    {P : ℕ → Property A} {l : ℕ} (seed : Seed p (P 0))
    (next : ∀ j, Advances (P j) (P (j+1)) l) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ r : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ 2*r ≤ n ∧
      ∀ j, Rich p r (k^(j+1)*n) (1/8) (P (j+1)) := by
  obtain ⟨a,pa,start⟩ := seed
  let t := min a (1/8)
  have pt : 0 < t := lt_min pa (by norm_num)
  have st : t/2 ≤ 1 := by linarith only [show t ≤ 1/8 from min_le_right _ _]
  obtain ⟨m,bd⟩ := Offer.budget (half_pos pt) st l
  obtain ⟨k,pk,short⟩ := plan p tr pos (half_pos pt) st (Nat.succ_pos m)
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨d,hs⟩ := eventually_atTop.1 short
    refine ⟨k+1,pk,?_⟩
    filter_upwards [uniform_redraw p k (by norm_num : (0:ℝ) < 1/16),
      eventually_ge_atTop d] with r hr dr
    obtain ⟨n,width,pn,initial⟩ := start r
    have step {b j : ℕ} (pb : 0 < b) (rb : r ≤ b) (yes : Rich p r b t (P j)) :
        Rich p r ((k+1)*b) (1/8) (P (j+1)) :=
      propagate p pb (Nat.succ_pos k) (hr b rb) pt st
        (fun c hc => bd c (Nat.le_of_succ_le hc)) (hs _ (dr.trans rb)) yes (next j)
    refine ⟨n,pn,width,?_⟩
    intro j
    induction j with
    | zero =>
      rw [pow_one]
      exact step pn (by omega) (Rich.mono p initial (min_le_left _ _))
    | succ j ih =>
      rw [pow_succ',Nat.mul_assoc]
      have big : n ≤ (k+1)^(j+1)*n := Nat.le_mul_of_pos_left n (by positivity)
      exact step (pn.trans_le big) (by omega) (Rich.mono p ih (min_le_right _ _))

end CutOverlaps.History.Junction.Whirl
end

/-! The original menu proof with its order witnesses retained. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {u t : ℝ}

open Bridge

theorem seed [Nonempty A] (tr : CommonStates.Readout.Trivial p.pair)
    (pos : AllLetters p) (pu : 0 < u) :
    Layer.Seed p (both μ u) := by
  let δ := u * weight μ u / 3
  have pd : 0 < δ := div_pos (mul_pos pu (weight_pos μ u)) (by norm_num)
  have size : δ + δ + δ ≤ u * weight μ u := by unfold δ; linarith
  obtain ⟨F,_,fin,cov⟩ :=
    (isCompact_univ (X := CompactTurn.kernel s)).finite_cover_balls pd
  let I := insert 1 F
  let z : I := ⟨1,mem_insert _ _⟩
  letI : Nonempty I := ⟨z⟩
  have fi : I.Finite := fin.insert _
  letI := fi.fintype
  have net (y : CompactTurn.kernel s) : ∃ i : I, dist y i.val < δ := by
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (cov (mem_univ y))
    exact ⟨⟨i,mem_insert_of_mem _ hi⟩,Metric.mem_ball.mp h⟩
  obtain ⟨k,P,σ,⟨t,pt,all⟩,ok⟩ := menu tr pos (fun i : I => i.val) pd
  refine ⟨t,pt,fun r => ?_⟩
  obtain ⟨n,h,pn,find⟩ := all r
  refine ⟨n,h,pn,fun T cheap => ?_⟩
  obtain ⟨l,b,w,hl,hb,hw,run⟩ := find T cheap
  choose v nv eq using fun i => run (σ i)
  obtain ⟨near,same⟩ := ok w hw
  obtain ⟨q,lq⟩ := design pu size (fun i : I => i.val) z rfl net w σ near same l b v eq
  obtain ⟨ν,hν,prop,live⟩ := push_design v lq
  have le : r ≤ n := by omega
  obtain ⟨e,he⟩ := border le hl hb
  refine ⟨ν,hν,⟨le,e,?_⟩,⟨prop,?_⟩,Layer.null_of_out ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := live x hx
    exact he _ _ (eq i)
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := live x hx
    obtain ⟨j,rfl⟩ := live y hy
    rw [eq i,eq j]
    exact ((orders w (σ i) (σ j)).append_left l).append_right b
  intro x hx
  obtain ⟨i,rfl⟩ := live x hx
  exact nv i

end CutOverlaps.History.Junction.Whirl
end
