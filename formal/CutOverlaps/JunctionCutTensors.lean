import CutOverlaps.JunctionClipping
import CutOverlaps.RotationCompactGroup
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Matrix coefficients of words and of two consecutive products. Tensoring the letter actions represents pointwise multiplication. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem tensor_word (U : A → E ≃ₗᵢ[ℝ] E) (V : A → F ≃ₗᵢ[ℝ] F)
    (x : Path A) (n : ℕ) (a : E) (b : F) :
    product (fun i => TensorProduct.congrIsometry (U i) (V i)) x n (a ⊗ₜ[ℝ] b) =
      (product U x n a) ⊗ₜ[ℝ] (product V x n b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [product_succ,TensorProduct.congrIsometry_apply,TensorProduct.congr_tmul]
    exact ih _ _
end

def coefficient (g : A → Turn K) (φ : C(Turn K, ℝ)) : Prop :=
  ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (U : A → E ≃ₗᵢ[ℝ] E) (a b : E),
    ∀ x m y n, φ (product g x m * product g y n) = ⟪a,product U x m (product U y n b)⟫

theorem coefficient.mul {φ ψ : C(Turn K, ℝ)}
    (a : coefficient g φ) (b : coefficient g ψ) : coefficient g (φ*ψ) := by
  obtain ⟨E,_,_,_,U,u,v,he⟩ := a
  obtain ⟨F,_,_,_,V,w,z,hf⟩ := b
  refine ⟨E ⊗[ℝ] F,inferInstance,inferInstance,inferInstance,
    fun i => TensorProduct.congrIsometry (U i) (V i),u ⊗ₜ[ℝ] w,v ⊗ₜ[ℝ] z,?_⟩
  intro x m y n
  rw [ContinuousMap.mul_apply,he,hf,tensor_word,tensor_word,TensorProduct.inner_tmul]

end Bridge
end CutOverlaps.History.Junction
end

/-! The model for the exterior is dominated uniformly by the product of the half-line marginals. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

variable {ε : ℝ}
namespace Seam
variable (s : Seam p r ε)

theorem model_le (a b : Word A r) {H : Set (Path A)} (mh : MeasurableSet H) :
    s.model a b H ≤ s.M^2 * (joint p.μ 0).real H := by
  let f := fun z : Path A × Path A =>
    s.h b (collar r z.2).2 * (s.h (collar r z.1).1 a * bit H (splice 0 z))
  let g := fun z : Path A × Path A => bit H (splice 0 z)
  have mg : Measurable g := (bit_m mh).comp (measurable_splice 0)
  have mf : Measurable f := ((s.right_meas b).comp measurable_snd).mul
    (((measurable_of_countable (fun u => s.h u a)).comp
      ((collar_m _).fst.comp measurable_fst)).mul mg)
  have low (z) : 0 ≤ f z := mul_nonneg (s.nn _ _) (mul_nonneg (s.nn _ _) (bit_range _ _).1)
  have le (z) : f z ≤ s.M^2 * g z := by
    unfold f g
    rw [←mul_assoc,sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (s.high _ _) (s.high _ _) (s.nn _ _) (zero_le_one.trans s.big))
      (bit_range _ _).1
  have ig : Integrable g (p.μ.prod p.μ) := unit_int mg fun _ => bit_abs _ _
  have i := ig.const_mul (s.M^2)
  have it : Integrable f (p.μ.prod p.μ) :=
    bound_int mf low fun z => (le z).trans (mul_le_of_le_one_right (sq_nonneg _) (bit_range _ _).2)
  have eq : (∫ z, g z ∂p.μ.prod p.μ) = (joint p.μ 0).real H := by
    unfold g
    rw [←integral_map (measurable_splice 0).aemeasurable (bit_m mh).aestronglyMeasurable]
    simp [bit,integral_indicator mh,joint]
  have h := integral_mono it i le
  rw [integral_const_mul,eq,integral_prod_symm _ it] at h
  simpa only [f,integral_const_mul,model,panel] using h

omit [MeasurableSingletonClass A] [Countable A] in
theorem model_empty (a b : Word A r) : s.model a b ∅ = 0 :=
  by simp [model,panel,bit]

end Seam

end Bridge
end CutOverlaps.History.Junction
end

/-! Separation on the full orthogonal group, equipped with the operator metric. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

def polynomials (g : A → Turn K) := Algebra.adjoin ℝ {φ | coefficient g φ}

def entry (a b : Space K) : C(Turn K, ℝ) :=
  ⟨fun U => ⟪a,U b⟫,continuous_const.inner
    ((matrix_isometry (K := K)).continuous.clm_apply continuous_const)⟩

theorem separates (g : A → Turn K) : (polynomials g).SeparatesPoints := by
  intro U V diff
  by_contra no
  apply diff
  apply DFunLike.ext
  intro b
  apply ext_inner_left ℝ
  intro a
  have mem : coefficient g (entry a b) :=
    ⟨Space K,inferInstance,inferInstance,inferInstance,g,a,b,fun _ _ _ _ => rfl⟩
  exact of_not_not fun ne => no ⟨_,⟨entry a b,Algebra.subset_adjoin mem,rfl⟩,ne⟩

theorem approximate_continuous (g : A → Turn K) (φ : C(Turn K, ℝ))
    {ε : ℝ} (pe : 0 < ε) :
    ∃ ψ ∈ polynomials g, ∀ U, |ψ U - φ U| ≤ ε := by
  obtain ⟨ψ,hψ⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      _ (separates g) φ ε pe
  refine ⟨ψ,ψ.property,fun U => ?_⟩
  rw [←Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm ((ψ : C(Turn K, ℝ))-φ) U).trans hψ.le

end Bridge
end CutOverlaps.History.Junction
end

/-! The event tested on the entire exterior may be chosen separately for every central word. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

variable {ε : ℝ}
namespace Seam
variable (s : Seam p r ε)

variable (hr : r ≤ n) (H : Word A n → Set (Path A))

def event (x : Path A) := bit (H (block 0 n x)) (exterior n x)

def partialRow (x : Path A) :=
  s.panel (leftEdge hr (block 0 n x)) (H (block 0 n x)) (shift n x)

theorem event_meas (mh : ∀ w, MeasurableSet (H w)) :
    Measurable (event H) := by
  have m : Measurable (fun z : Word A n × Path A => bit (H z.1) z.2) :=
    measurable_from_prod_countable_right fun w => bit_m (mh w)
  exact m.comp ((measurable_block 0 n).prodMk (exterior_m n))

theorem partial_meas (mh : ∀ w, MeasurableSet (H w)) :
    Measurable (s.partialRow hr H) := by
  have m : Measurable (fun z : Word A n × Path A =>
      s.panel (leftEdge hr z.1) (H z.1) z.2) :=
    measurable_from_prod_countable_right fun w => s.panel_meas (leftEdge hr w) (mh w)
  exact m.comp ((measurable_block 0 n).prodMk (measurable_shift _))

theorem initial_cut (mh : ∀ w, MeasurableSet (H w)) :
    |(∫ x, event H x ∂p.μ) - ∫ x, s.partialRow hr H x ∂p.μ| ≤ ε := by
  have eq (x y : Path A) :
      event H (splice 0 (x,y)) = bit (H (block 0 n y)) (splice 0 (x,shift n y)) := by
    rw [event,(first_glue (n := n) x y).1,(first_glue (n := n) x y).2]
  have le := s.comparison (event_meas H mh) (fun x => bit_range _ _)
  simpa only [eq,partialRow,panel,fun x => (edges_path hr x).1] using le

omit [MeasurableSingletonClass A] [Countable A] in
theorem remove_cut (x y : Path A) :
    s.partialRow hr H (shift (-(n:ℤ)) (splice 0 (x,y))) =
      s.panel (leftEdge hr (block 0 n (shift (-(n:ℤ)) x)))
        (H (block 0 n (shift (-(n:ℤ)) x))) y := by
  obtain ⟨u,e⟩ := final_glue x y n
  simp only [partialRow,u,panel,e]

end Seam

end Bridge
end CutOverlaps.History.Junction
end

/-! Bounded weighted tests of a finite product define linear functionals of norm at most one. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

structure TestLaw (A : Type*) [MeasurableSpace A] (K : Type u) [Fintype K] where
  w : Path A → ℝ
  mw : Measurable w
  bdd : ∀ x, |w x| ≤ 1
  R : Path A → Turn K
  reads : ∃ n, Reads n R

namespace TestLaw

variable (p : Law A) (h : TestLaw A K)

theorem it (φ : C(Turn K, ℝ)) :
    Integrable (fun x => h.w x * φ (h.R x)) p.μ := by
  obtain ⟨n,rd⟩ := h.reads
  have m : Reads n (fun x => φ (h.R x)) := fun _ _ a => congrArg φ (rd _ _ a)
  apply (integrable_const ‖φ‖).mono' (h.mw.mul m.meas).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.bdd x)).trans
    (ContinuousMap.norm_coe_le_norm _ _)

def eval : C(Turn K, ℝ) →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, h.w x * φ (h.R x) ∂p.μ
  map_add' φ ψ := by
    simp only [ContinuousMap.add_apply,mul_add,integral_add (h.it p φ) (h.it p ψ)]
  map_smul' c φ := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (h.w _) c]
    exact integral_const_mul _ _

omit [Countable A] [MeasurableSingletonClass A] in
theorem bound (φ : C(Turn K, ℝ)) {ε : ℝ} (b : ∀ U, |φ U| ≤ ε) :
    |∫ x, h.w x * φ (h.R x) ∂p.μ| ≤ ε := by
  rw [←Real.norm_eq_abs]
  suffices ‖∫ x, h.w x * φ (h.R x) ∂p.μ‖ ≤ ε * p.μ.real univ by simpa
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.bdd _)).trans (b _)

end TestLaw
end Bridge
end CutOverlaps.History.Junction
end

/-! At the second cut the first weight integrates to at most one. The error cost of this replacement is independent of the truncation height. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

variable {ε : ℝ}
namespace Seam
variable (s : Seam p r ε)

variable (hr : r ≤ n) (H : Word A n → Set (Path A))

def expense (w : Word A n) (y : Path A) :=
  s.h (rightEdge hr w) (collar r y).2 * s.panel (leftEdge hr w) (H w) y

theorem expense_meas (mh : ∀ w, MeasurableSet (H w)) :
    Measurable (fun z : Word A n × Path A => s.expense hr H z.1 z.2) :=
  measurable_from_prod_countable_right fun w =>
    (s.right_meas (rightEdge hr w)).mul (s.panel_meas (leftEdge hr w) (mh w))

theorem final_cut (mh : ∀ w, MeasurableSet (H w)) :
    |(∫ x, s.partialRow hr H x ∂p.μ) -
      ∫ x, s.model (leftEdge hr (block 0 n x)) (rightEdge hr (block 0 n x))
        (H (block 0 n x)) ∂p.μ| ≤ ε := by
  let f := fun z : Path A × Path A => s.expense hr H (block 0 n z.1) z.2
  have mf : Measurable f := (s.expense_meas hr H mh).comp
    (((measurable_block _ _).comp measurable_fst).prodMk measurable_snd)
  have i : Integrable f (p.μ.prod p.μ) := bound_int mf
    (fun z => (s.right_bound _ _ (mh (block 0 n z.1)) z.2).1)
    (fun z => (s.right_bound _ _ (mh (block 0 n z.1)) z.2).2)
  have eq : (∫ x, s.model (leftEdge hr (block 0 n x)) (rightEdge hr (block 0 n x))
      (H (block 0 n x)) ∂p.μ) =
      ∫ y, ∫ x, s.h (collar r x).1 (collar r y).2 *
        s.partialRow hr H (shift (-(n:ℤ)) (splice 0 (x,y))) ∂p.μ ∂p.μ := by
    refine (integral_prod f i).symm.trans ((integral_prod_symm f i).trans ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine (undo_cut p (mf.comp (measurable_id.prodMk (measurable_const (a := y)))) n).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    have e : rightEdge hr (block 0 n (shift (-(n:ℤ)) x)) = (collar r x).1 := by
      rw [(edges_path hr _).2]
      congr 2
      funext j
      simp [shift]
    simp only [Function.comp_apply,id_eq,f,expense,e,s.remove_cut]
  rw [eq,←undo_cut p (s.partial_meas hr H mh) n]
  exact s.comparison ((s.partial_meas hr H mh).comp (measurable_shift _))
    (fun _ => s.panel_unit _ (mh _) _)

theorem two_cuts (mh : ∀ w, MeasurableSet (H w)) :
    |(∫ x, event H x ∂p.μ) -
      ∫ x, s.model (leftEdge hr (block 0 n x)) (rightEdge hr (block 0 n x))
        (H (block 0 n x)) ∂p.μ| ≤ ε + ε :=
  (abs_sub_le _ _ _).trans (add_le_add (s.initial_cut hr H mh) (s.final_cut hr H mh))

end Seam

end Bridge
end CutOverlaps.History.Junction
end

/-! The discrepancy between an observed word and a comparison with a prescribed left factor. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

variable {S T : Set (Path A)}

def tested (g : A → Turn K) (ms : MeasurableSet S) (rd : Reads r (bit T))
    (n : ℕ) : TestLaw A K where
  w x := bit S x * bit T (shift ((n-r:ℕ):ℤ) x)
  mw := (bit_m ms).mul (rd.meas.comp (measurable_shift _))
  bdd x := by
    rw [abs_mul]
    exact mul_le_one₀ (bit_abs _ _) (abs_nonneg _) (bit_abs _ _)
  R x := product g x n
  reads := ⟨n,product_reads g n⟩

def prescribed (p : Law A) (g : A → Turn K) (S T : Set (Path A))
    (V : Turn K) (n : ℕ) : TestLaw A K where
  w _ := p.μ.real S * p.μ.real T
  mw := measurable_const
  bdd x := by
    rw [abs_of_nonneg (by positivity)]
    have le (D : Set (Path A)) : p.μ.real D ≤ 1 :=
      (measureReal_mono (subset_univ D)).trans probReal_univ.le
    exact mul_le_one₀ (le S) measureReal_nonneg (le T)
  R x := V * product g x n
  reads := ⟨n,fun _ _ h => congrArg (V * ·) (product_reads g n _ _ h)⟩

def difference (p : Law A) (g : A → Turn K) (ms : MeasurableSet S)
    (rd : Reads r (bit T)) (x₀ : Path A) (m n : ℕ) : C(Turn K, ℝ) →ₗ[ℝ] ℝ :=
  (tested g ms rd (m+n)).eval p - (prescribed p g S T (product g x₀ m) n).eval p

theorem difference_apply (p : Law A) (g : A → Turn K) (ms : MeasurableSet S)
    (rd : Reads r (bit T)) (x₀ : Path A) (m n : ℕ) (φ : C(Turn K, ℝ)) :
    difference p g ms rd x₀ m n φ =
      (∫ x, bit S x * bit T (shift ((m+n-r:ℕ):ℤ) x) * φ (product g x (m+n)) ∂p.μ) -
        p.μ.real S * p.μ.real T * (∫ x, φ (product g x₀ m * product g x n) ∂p.μ) := by
  rw [←integral_const_mul]
  rfl

theorem difference_bound (p : Law A) (g : A → Turn K) (ms : MeasurableSet S)
    (rd : Reads r (bit T)) (x₀ : Path A) (m n : ℕ) (φ : C(Turn K, ℝ))
    {ε : ℝ} (b : ∀ U, |φ U| ≤ ε) : |difference p g ms rd x₀ m n φ| ≤ ε + ε :=
  (abs_sub _ _).trans (add_le_add ((tested g ms rd (m+n)).bound p φ b)
    ((prescribed p g S T (product g x₀ m) n).bound p φ b))
end Bridge
end CutOverlaps.History.Junction
end

/-! Average the posterior of a word-dependent event, including zero-mass central words. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

variable {ε : ℝ}
namespace Seam
variable (s : Seam p r ε)

variable (hr : r ≤ n) (H : Word A n → Set (Path A))

theorem outside_integrable (p : Law A) :
    Integrable (fun x => outside p (block 0 n x) (H (block 0 n x))) p.μ :=
  bound_int ((measurable_of_countable (fun w => outside p w (H w))).comp (measurable_block _ _))
    (fun _ => (outside_range _ _ _).1) (fun _ => (outside_range _ _ _).2)

theorem tower (p : Law A) (mh : ∀ w, MeasurableSet (H w)) :
    (∫ x, outside p (block 0 n x) (H (block 0 n x)) ∂p.μ) = ∫ x, event H x ∂p.μ := by
  let L := fun v : Word A n => {x | block 0 n x = v}
  have m : ∀ v, MeasurableSet (L v) := letters_m
  have cover : (⋃ v, L v) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨block 0 n x,rfl⟩
  have pair : Pairwise (Function.onFun Disjoint L) := by
    intro a b ne
    exact disjoint_left.mpr fun x ha hb => ne ((show block 0 n x = a from ha).symm.trans hb)
  have i := outside_integrable H p
  have j := real_int p (event_meas H mh) (fun _ => bit_abs _ _)
  rw [← setIntegral_univ,← setIntegral_univ (μ := p.μ) (f := event H),← cover,
    integral_iUnion m pair i.integrableOn,integral_iUnion m pair j.integrableOn]
  apply tsum_congr
  intro v
  let U := exterior n ⁻¹' H v
  have mu : MeasurableSet U := exterior_m _ (mh _)
  have e : EqOn (fun x => outside p (block 0 n x) (H (block 0 n x)))
      (fun _ => outside p v (H v)) (L v) :=
    fun _ h => congrArg (fun w => outside p w (H w)) h
  have z : EqOn (event H) (bit U) (L v) := by
    intro x hx
    rw [event,show block 0 n x = v from hx,bit_comp]
  rw [setIntegral_congr_fun (m v) e,setIntegral_const,smul_eq_mul,
    setIntegral_congr_fun (m v) z]
  change mass p v * outside p v (H v) = _
  rw [mass_mul_outside,bit,integral_indicator mu,Measure.restrict_restrict mu,inter_comm]
  simp [L,U]

def residual (w : Word A n) (H : Set (Path A)) :=
  outside p w H - s.model (leftEdge hr w) (rightEdge hr w) H

theorem mean_deviation (mh : ∀ w, MeasurableSet (H w)) :
    |∫ x, s.residual hr (block 0 n x) (H (block 0 n x)) ∂p.μ| ≤ ε+ε := by
  let F := fun w => s.model (leftEdge hr w) (rightEdge hr w) (H w)
  have i : Integrable (fun x => F (block 0 n x)) p.μ :=
    bound_int ((measurable_of_countable F).comp (measurable_block _ _))
      (fun x => (s.model_bound _ _ (mh _)).1) (fun x => (s.model_bound _ _ (mh _)).2)
  unfold residual
  rw [integral_sub (outside_integrable H p) i,tower H p mh]
  exact s.two_cuts hr H mh

end Seam

end Bridge
end CutOverlaps.History.Junction
end

/-! Insertion for all polynomial tests by linearity. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

variable {S T : Set (Path A)}
variable {φ ψ : C(Turn K, ℝ)}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem product_class (h : φ ∈ Submonoid.closure {u | coefficient g u}) :
    φ = 1 ∨ coefficient g φ := by
  induction h using Submonoid.closure_induction with
  | mem _ h => exact Or.inr h
  | one => exact Or.inl rfl
  | mul x y _ _ a b =>
    rcases a with rfl|a
    · rwa [one_mul]
    rcases b with rfl|b
    · rw [mul_one]; exact Or.inr a
    exact Or.inr (a.mul b)

theorem polynomial (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    (ms : MeasurableSet S) (rd : Reads r (bit T))
    (x₀ : Path A) (m : ℕ) (h : φ ∈ polynomials g) :
    Tendsto (fun n => difference p g ms rd x₀ m n φ) atTop (𝓝 0) := by
  change φ ∈ (Algebra.adjoin ℝ {u | coefficient g u}).toSubmodule at h
  rw [Algebra.adjoin_eq_span] at h
  induction h using Submodule.span_induction with
  | mem u hu =>
    simp_rw [difference_apply]
    rcases product_class (g := g) hu with rfl | ⟨E,_,_,_,F,a,b,e⟩
    · simpa only [trivial_product,r_inner,one_mul,ContinuousMap.one_apply] using
        insertion tr pos ms rd (idAction A) 1 1 x₀ m
    have lhs (x : Path A) (j : ℕ) : u (product g x j) = ⟪a,product F x j b⟫ := by
      have k := e x j x 0
      rw [show product g x 0 = 1 by rfl,mul_one,product_zero] at k
      exact k
    simp_rw [e,lhs]
    exact insertion tr pos ms rd F a b x₀ m
  | zero => simp
  | add u v _ _ a b =>
    simp_rw [map_add]
    simpa only [add_zero] using a.add b
  | smul c u _ a =>
    simp_rw [map_smul,smul_eq_mul]
    simpa only [mul_zero] using a.const_mul c
end Bridge
end CutOverlaps.History.Junction
end

/-! Use one measurable test per word to pass from uniform comparison to pointwise bounds off a set of small mass. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

variable {ε : ℝ}
namespace Seam
variable (s : Seam p r ε)

variable (hr : r ≤ n) (H : Word A n → Set (Path A))

theorem deviation_int (mh : ∀ w, MeasurableSet (H w)) :
    Integrable (fun x => s.residual hr (block 0 n x) (H (block 0 n x))) p.μ := by
  let F := fun w => s.model (leftEdge hr w) (rightEdge hr w) (H w)
  have i : Integrable (fun x => F (block 0 n x)) p.μ :=
    bound_int ((measurable_of_countable F).comp (measurable_block _ _))
      (fun x => (s.model_bound _ _ (mh _)).1) (fun x => (s.model_bound _ _ (mh _)).2)
  exact (outside_integrable H p).sub i

def excessSet (t a : ℝ) :=
  {w : Word A n | ∃ H, MeasurableSet H ∧ a < t*s.residual hr w H}

theorem deviation_tail {a t : ℝ} (pu : |t| = 1) :
    a * p.μ.real (block 0 n ⁻¹' s.excessSet hr t a) ≤ ε + ε := by
  let T := s.excessSet hr t a
  have avail (w : Word A n) : ∃ U, MeasurableSet U ∧ bit T w * a ≤ t*s.residual hr w U := by
    by_cases h : w ∈ T
    · obtain ⟨U,mu,gt⟩ := h
      refine ⟨U,mu,?_⟩
      rw [bit,indicator_of_mem (show w ∈ T from ⟨U,mu,gt⟩),one_mul]
      exact gt.le
    exact ⟨∅,MeasurableSet.empty,by simp [bit,h,residual,model_empty,outside]⟩
  choose U mU bound using avail
  have mt : MeasurableSet (block 0 n ⁻¹' T) :=
    measurable_block _ _ (Set.Countable.measurableSet (to_countable _))
  have i := (real_int p (bit_m mt) (bit_abs _)).mul_const a
  have j := (s.deviation_int hr U mU).const_mul t
  have le := integral_mono i j fun x => by
    simp only [←bit_comp]
    exact bound _
  have massbit : (∫ x, bit (block 0 n ⁻¹' T) x ∂p.μ) = p.μ.real (block 0 n ⁻¹' T) :=
    by simp [bit,integral_indicator mt]
  rw [integral_mul_const,massbit,mul_comm _ a,integral_const_mul] at le
  exact (le.trans (le_abs_self _)).trans (by
    rw [abs_mul,pu,one_mul]
    exact s.mean_deviation hr U mU)

theorem good_band {a : ℝ} (pa : 0 < a) :
    ∃ V : Set (Word A n), p.μ.real (block 0 n ⁻¹' Vᶜ) ≤ (ε+ε)/a+(ε+ε)/a ∧
      ∀ w ∈ V, ∀ H, MeasurableSet H → |s.residual hr w H| ≤ a := by
  let S := s.excessSet hr 1 a
  let T := s.excessSet hr (-1) a
  refine ⟨(S ∪ T)ᶜ,?_,fun w hw U mu => ?_⟩
  · rw [compl_compl,preimage_union]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [le_div_iff₀ pa,mul_comm]
      exact s.deviation_tail hr abs_one
    rw [le_div_iff₀ pa,mul_comm]
    exact s.deviation_tail hr (by norm_num : |(-1:ℝ)| = 1)
  apply abs_le.mpr
  constructor
  · exact le_of_not_gt fun h => hw (Or.inr ⟨U,mu,by linarith⟩)
  exact le_of_not_gt fun h => hw (Or.inl ⟨U,mu,by linarith⟩)

end Seam

end Bridge
end CutOverlaps.History.Junction
end

/-! A prescribed rotation prefix may be inserted on the comparison side, even if the corresponding word is forbidden. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

variable {S T : Set (Path A)}
variable {φ ψ : C(Turn K, ℝ)}

theorem translate (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    (ms : MeasurableSet S) (rd : Reads r (bit T))
    (g : A → Turn K) (x₀ : Path A) (m : ℕ) (φ : C(Turn K, ℝ)) :
    Tendsto (fun n : ℕ =>
      (∫ x, bit S x * bit T (shift ((m+n-r:ℕ):ℤ) x) * φ (product g x (m+n)) ∂p.μ) -
        p.μ.real S * p.μ.real T * (∫ x, φ (product g x₀ m * product g x n) ∂p.μ))
          atTop (𝓝 0) := by
  simp_rw [←difference_apply p g ms rd x₀ m]
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  obtain ⟨ψ,hψ,low⟩ := approximate_continuous g φ (show 0 < ε/4 by positivity)
  have small := Metric.tendsto_nhds.mp (polynomial tr pos ms rd x₀ m hψ)
    (ε/2) (by positivity)
  filter_upwards [small] with n hn
  rw [Real.dist_eq,sub_zero] at hn ⊢
  let d := difference p g ms rd x₀ m n
  have e := difference_bound p g ms rd x₀ m n (ψ - φ) low
  rw [map_sub] at e
  change |d ψ| < ε/2 at hn
  change |d ψ - d φ| ≤ ε/4 + ε/4 at e
  change |d φ| < ε
  have a := abs_sub_abs_le_abs_sub (d φ) (d ψ)
  rw [abs_sub_comm (d φ) (d ψ)] at a
  linarith only [e,a,hn]
end Bridge
end CutOverlaps.History.Junction
end

/-! Only a fixed finite list of boundary words needs to be retained, independent of the central length. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

theorem finite_values {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Countable Y]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (mf : Measurable f)
    {δ : ℝ} (pd : 0 < δ) :
    ∃ F : Finset Y, μ.real {x | f x ∉ F} ≤ δ := by
  let S : Finset Y → Set X := fun F => {x | f x ∉ F}
  have m (F) : MeasurableSet (S F) := mf (Set.Countable.measurableSet
    (to_countable {y : Y | y ∉ F}))
  have t : Tendsto (fun F => ∫ x, bit (S F) x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun F => (bit_m (m F)).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun F => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact bit_abs _ _
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({f x} : Finset Y)] with F hF
    have hx : f x ∈ F := hF (Finset.mem_singleton_self _)
    simp [bit,S,hx]
  obtain ⟨F,small⟩ := (t.eventually (gt_mem_nhds pd)).exists
  refine ⟨F,?_⟩
  change μ.real (S F) ≤ δ
  simpa [bit, integral_indicator (m F)] using small.le

def palette (F : Finset (Word A r)) (hr : r ≤ n) (w : Word A n) :=
  (if h : leftEdge hr w ∈ F then some (⟨leftEdge hr w,h⟩ : F) else none,
   if h : rightEdge hr w ∈ F then some (⟨rightEdge hr w,h⟩ : F) else none)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem palette_eq {F : Finset (Word A r)} {v w : Word A n} (hr : r ≤ n)
    (a : leftEdge hr v ∈ F) (b : rightEdge hr v ∈ F)
    (c : leftEdge hr w ∈ F) (d : rightEdge hr w ∈ F)
    (e : palette F hr w = palette F hr v) :
    leftEdge hr w = leftEdge hr v ∧ rightEdge hr w = rightEdge hr v := by
  simp [palette,a,b,c,d] at e
  exact e

theorem fringe_cost (p : Law A) (F : Finset (Word A r)) (hr : r ≤ n) :
    p.μ.real {x | leftEdge hr (block 0 n x) ∉ F} =
      p.μ.real {x | block 0 r x ∉ F} ∧
    p.μ.real {x | rightEdge hr (block 0 n x) ∉ F} =
      p.μ.real {x | block 0 r x ∉ F} := by
  let T := {x | block 0 r x ∉ F}
  have mt : MeasurableSet T := measurable_block _ _
    (Set.Countable.measurableSet (to_countable {y : Word A r | y ∉ F}))
  refine ⟨rfl,?_⟩
  have eq : {x | rightEdge hr (block 0 n x) ∉ F} = shift ((n-r:ℕ):ℤ) ⁻¹' T := by
    have e (x : Path A) : rightEdge hr (block 0 n x) = block 0 r (shift (n-r : ℕ) x) := by
      funext j
      simp [rightEdge,block,shift]
    ext x
    simp only [mem_setOf_eq,e,mem_preimage,T]
  rw [eq]
  exact (p.moves _).measureReal_preimage mt.nullMeasurableSet

end Bridge
end CutOverlaps.History.Junction
end
