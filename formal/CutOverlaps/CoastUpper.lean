import CutOverlaps.HistoryAction
import CutOverlaps.HistoryAlternative
import CutOverlaps.HistoryApprox
import CutOverlaps.HistoryFlow
import CutOverlaps.HistoryMarkerReal
import CutOverlaps.HistoryNested
import CutOverlaps.HistoryReturns
import CutOverlaps.HistoryZoom
import CutOverlaps.LineStatement
import HolomorphicOverlaps.PlanePrescribed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.ContinuousMap.Compact

/-! The real resolvent for a continuous upper-half-plane-valued function. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

variable {K : Set ℂ} [CompactSpace K]

/-- For a function valued in the upper half-plane, the inverse belongs
to every closed real algebra of continuous functions containing it.
The resolvent has no obstruction to continuation along the real line. -/
theorem real_inverse (S : Subalgebra ℝ C(K,ℂ)) (closed : IsClosed (S : Set C(K,ℂ)))
    {f : C(K,ℂ)} (mem : f ∈ S) (upper : ∀ z : K, 0 < (f z).im) :
    ∃ g : C(K,ℂ), g ∈ S ∧ ∀ z : K, g z = (f z)⁻¹ := by
  letI : IsClosed (S : Set C(K,ℂ)) := closed
  let x : S := ⟨f,mem⟩
  have empty : spectrum ℝ f = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro r
    have nz (z : K) : (r:ℂ) - f z ≠ 0 := sub_ne_zero.mpr fun e =>
      (upper z).ne (by simpa using congrArg Complex.im e)
    rw [spectrum.notMem_iff,isUnit_iff_exists_inv]
    refine ⟨⟨fun z => ((r:ℂ)-f z)⁻¹,
      (by fun_prop : Continuous fun z : K => (r:ℂ)-f z).inv₀ nz⟩,?_⟩
    ext z
    exact mul_inv_cancel₀ (nz z)
  have restrict : spectrum ℝ x = spectrum ℝ f := by
    apply Subalgebra.spectrum_eq_of_isPreconnected_compl S x
    change IsPreconnected (spectrum ℝ f)ᶜ
    rw [empty,compl_empty]
    exact isPreconnected_univ
  have available : (0:ℝ) ∉ spectrum ℝ x := by rw [restrict,empty]; exact notMem_empty _
  rw [spectrum.notMem_iff,map_zero,zero_sub] at available
  have unit : IsUnit x := by simpa only [neg_neg] using available.neg
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp unit
  refine ⟨g,g.property,?_⟩
  intro z
  have hz := congrArg (fun b : S => (b : C(K,ℂ)) z) hg
  change f z * (g : C(K,ℂ)) z = 1 at hz
  exact (inv_eq_of_mul_eq_one_right hz).symm

end CutOverlaps.History.Upper
end

/-! Newton iteration and the distance ratio to opposite imaginary roots. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

/-- The Newton iteration of z²+1 on the upper half-plane. -/
def newton (z : ℂ) := (z-z⁻¹)/2

def error (z : ℂ) := ‖z-Complex.I‖ / ‖z+Complex.I‖

theorem nonzero {z : ℂ} (h : 0 < z.im) : z ≠ 0 := fun e => by simp [e] at h

theorem denom {z : ℂ} (h : 0 < z.im) : 0 < ‖z+Complex.I‖ :=
  norm_pos_iff.mpr (nonzero (by simp; linarith only [h]))

theorem error_lt {z : ℂ} (h : 0 < z.im) : error z < 1 := by
  rw [error,div_lt_one (denom h)]
  have sq : ‖z-Complex.I‖^2 < ‖z+Complex.I‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.I_re,
      sub_zero,Complex.sub_im,Complex.I_im,Complex.add_re,add_zero,Complex.add_im]
    linarith only [h]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) sq

theorem positive {z : ℂ} (h : 0 < z.im) : 0 < (newton z).im := by
  have pos := Complex.normSq_pos.mpr (nonzero h)
  have g : newton z = ((1/2:ℝ):ℂ) * (z-z⁻¹) := by
    rw [newton,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [g,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,Complex.sub_im,
    Complex.inv_im,neg_div,sub_neg_eq_add]
  positivity

theorem squared {z : ℂ} (h : 0 < z.im) : error (newton z) = error z ^ 2 := by
  have nz := nonzero h
  have low : newton z - Complex.I = (z-Complex.I)^2/(2*z) := by
    unfold newton
    field_simp
    linear_combination -Complex.I_sq
  have high : newton z + Complex.I = (z+Complex.I)^2/(2*z) := by
    unfold newton
    field_simp
    linear_combination -Complex.I_sq
  rw [error,error,low,high,norm_div,norm_div,norm_pow,norm_pow,
    div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr (mul_ne_zero (by norm_num) nz)),div_pow]

end CutOverlaps.History.Upper
end

/-! Every sufficiently small prescribed invariant tube has a slightly larger guard domain. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

open HolomorphicOverlaps AnalyticOverlaps.Field
variable {ι κ : Type*} {Ω D L Δ S E : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {a b : ℝ} {p q : ℕ → List ι} {i : ι}

theorem neighborhoods [Finite ι] (i : ι) (tube : ∀ j, TubeBranch S (φ j)) (openS : IsOpen S)
    (compact : IsCompact E) (convex : Convex ℝ E) (inner : E ⊆ S)
    (inv : ∀ j, MapsTo (φ j) E E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∃ d > t,
      Neighborhood (thickening t E) (thickening d E) φ ∧ closure (thickening d E) ⊆ S := by
  obtain ⟨ρ,hρ,hρ',bound⟩ := uniform_shrink i tube
  obtain ⟨v,hv,wide⟩ := compact.exists_cthickening_subset_open openS inner
  filter_upwards [Ioo_mem_nhdsGT hv] with t ht
  obtain ⟨d,big,small⟩ := exists_between (lt_min ht.2
    ((lt_div_iff₀' hρ).mpr (mul_lt_of_lt_one_left ht.1 hρ')))
  have pd := ht.1.trans big
  have size := (lt_div_iff₀' hρ).mp (lt_min_iff.mp small).2
  have sub := (cthickening_mono (lt_min_iff.mp small).1.le E).trans wide
  have sub' := (thickening_subset_cthickening d E).trans sub
  have image (j) : MapsTo (φ j) (thickening d E) (thickening t E) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    refine mem_thickening_iff.mpr ⟨φ j y,inv j hy,?_⟩
    exact (bound j x (sub' hx) y (inner hy)).trans_lt
      ((mul_le_mul_of_nonneg_left hxy.le hρ.le).trans_lt size)
  exact ⟨ht.1,d,big,⟨isOpen_thickening,compact.isBounded.thickening.isCompact_closure,
    isOpen_thickening,(convex.thickening _).isPreconnected,
    (closure_thickening_subset_cthickening _ _).trans (cthickening_subset_thickening' pd big _),
    fun j => ⟨(tube j).analytic.mono sub',(image j).mono_right (thickening_mono big.le E),
      fun z hz => (tube j).noncritical z (sub' hz)⟩,
    fun j => (tube j).injective.mono sub',image⟩,
    (closure_thickening_subset_cthickening _ _).trans sub⟩

end CutOverlaps.History.Upper
end

/-! The imaginary constant in a closed real subalgebra. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

variable {K : Set ℂ} [CompactSpace K]

theorem refine_error (S : Subalgebra ℝ C(K,ℂ)) (closed : IsClosed (S : Set C(K,ℂ)))
    {f : C(K,ℂ)} (mem : f ∈ S) (upper : ∀ z : K, 0 < (f z).im) (n : ℕ) :
    ∃ g : C(K,ℂ), g ∈ S ∧ ∀ z : K, 0 < (g z).im ∧
      error (g z) ≤ error (f z) ^ (n+1) := by
  induction n with
  | zero => exact ⟨f,mem,fun z => ⟨upper z,by simp⟩⟩
  | succ n ih =>
    obtain ⟨g,m,h⟩ := ih
    obtain ⟨v,mv,ev⟩ := real_inverse S closed m (fun z => (h z).1)
    refine ⟨(1/2:ℝ) • (g-v),S.smul_mem (S.sub_mem m mv) _,?_⟩
    intro z
    have e : ((1/2:ℝ) • (g-v)) z = newton (g z) := by
      rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,ev,Complex.real_smul,newton]
      push_cast
      ring
    rw [e]
    refine ⟨positive (h z).1,?_⟩
    rw [squared (h z).1,pow_two,pow_succ]
    have nonneg : 0 ≤ error (f z) := by unfold error; positivity
    exact mul_le_mul (h z).2 ((h z).2.trans
      (pow_le_of_le_one nonneg (error_lt (upper z)).le (by omega)))
      (by unfold error; positivity) (by positivity)

/-- Any closed real subalgebra containing an upper-half-plane-valued
function contains the constant i. -/
theorem imaginary [Nonempty K] (S : Subalgebra ℝ C(K,ℂ)) (closed : IsClosed (S : Set C(K,ℂ)))
    {f : C(K,ℂ)} (mem : f ∈ S) (upper : ∀ z : K, 0 < (f z).im) :
    ContinuousMap.const K Complex.I ∈ S := by
  have cont : Continuous (fun z : K => error (f z)) := by
    unfold error
    exact (by fun_prop : Continuous fun z : K => ‖f z-Complex.I‖).div
      (by fun_prop) (fun z => (denom (upper z)).ne')
  obtain ⟨w,_,peak⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.continuousOn
  let q := error (f w)
  have q0 : 0 ≤ q := by unfold q error; positivity
  have q1 : q < 1 := error_lt (upper w)
  change ContinuousMap.const K Complex.I ∈ (S : Set C(K,ℂ))
  rw [← closed.closure_eq,Metric.mem_closure_iff]
  intro ε pos
  have a : Tendsto (fun n : ℕ => q^n * (ε+2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const (ε+2)
  obtain ⟨n,small⟩ := (a.eventually_lt_const pos).exists
  obtain ⟨g,hg,bound⟩ := refine_error S closed mem upper n
  refine ⟨g,hg,?_⟩
  rw [dist_comm,dist_eq_norm,ContinuousMap.norm_lt_iff _ pos]
  intro z
  change ‖g z - Complex.I‖ < ε
  have h : error (g z) ≤ q^n := by
    refine (bound z).2.trans ?_
    have nn : 0 ≤ error (f z) := by unfold error; positivity
    exact (pow_le_pow_left₀ nn (peak (mem_univ z)) (n+1)).trans
      (pow_le_pow_of_le_one q0 q1.le (by omega))
  have gap := (div_le_iff₀ (denom (bound z).1)).mp h
  have triangle : ‖g z+Complex.I‖ ≤ ‖g z-Complex.I‖+2 := by
    rw [show g z + Complex.I = (g z-Complex.I)+2*Complex.I by ring]
    simpa using norm_add_le (g z-Complex.I) (2*Complex.I)
  have pay := gap.trans (mul_le_mul_of_nonneg_left triangle (pow_nonneg q0 n))
  by_contra! bad
  have slack := mul_le_mul_of_nonneg_right (pow_le_one₀ q0 q1.le (n:=n)) (sub_nonneg.mpr bad)
  linarith only [pay,slack,small]

end CutOverlaps.History.Upper
end

/-! Approximation on any compact set in the strict upper half-plane by a polynomial with real coefficients. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

open AnalyticOverlaps.Field HolomorphicOverlaps
open Polynomial

variable {K : Set ℂ} {ε : ℝ}

theorem approximate (compact : IsCompact K) (upper : ∀ z ∈ K, 0 < z.im)
    (pos : 0 < ε) : ∃ P : ℝ[X], ∀ z ∈ K, ‖evaluate P z - Complex.I‖ < ε := by
  rcases K.eq_empty_or_nonempty with e|ne
  · exact ⟨0,fun z hz => (notMem_empty z (e ▸ hz)).elim⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI : Nonempty K := ne.to_subtype
  let f : C(K,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
  let S := Algebra.adjoin ℝ ({f} : Set C(K,ℂ))
  have mem : f ∈ S := Algebra.subset_adjoin (mem_singleton f)
  have hit := imaginary S.topologicalClosure S.isClosed_topologicalClosure
    (S.le_topologicalClosure mem) (fun z => upper z z.property)
  change ContinuousMap.const K Complex.I ∈ closure (S : Set C(K,ℂ)) at hit
  obtain ⟨g,pg,close⟩ := Metric.mem_closure_iff.mp hit ε pos
  change g ∈ Algebra.adjoin ℝ ({f} : Set C(K,ℂ)) at pg
  rw [Algebra.adjoin_singleton_eq_range_aeval] at pg
  obtain ⟨P,rfl⟩ := pg
  rw [dist_comm,dist_eq_norm,ContinuousMap.norm_lt_iff _ pos] at close
  refine ⟨P,?_⟩
  intro z hz
  let φ := ContinuousMap.evalAlgHom ℝ ℂ (⟨z,hz⟩ : K)
  change ‖aeval (φ f) P - Complex.I‖ < ε
  rw [aeval_algHom_apply]
  exact close ⟨z,hz⟩

theorem quadratic_approx (compact : IsCompact K) (upper : ∀ z ∈ K, 0 < z.im)
    (pos : 0 < ε) (a b c : ℂ) :
    ∃ P : ℝ[X], ∀ z ∈ K, ‖evaluate P z - quadratic a b c z‖ ≤ ε := by
  obtain ⟨M,bound⟩ := compact.exists_bound_of_continuousOn
    (quadratic_analytic a.im b.im c.im _).continuousOn
  let B := max 1 M
  have pb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨P,close⟩ := approximate compact upper (div_pos pos pb)
  refine ⟨model a.re b.re c.re + P * model a.im b.im c.im,?_⟩
  intro z hz
  rw [model_diff,norm_mul]
  exact (mul_le_mul (close z hz).le ((bound z hz).trans (le_max_right _ _))
    (norm_nonneg _) (div_nonneg pos.le pb.le)).trans_eq (div_mul_cancel₀ _ pb.ne')

end CutOverlaps.History.Upper
end

/-! Schedule control on arbitrary compact upper sets in the invariant inner domain. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

open HolomorphicOverlaps AnalyticOverlaps.Field

variable {ι : Type*} {Ω D L J K Q : Set ℂ} {φ : ι → ℂ → ℂ}
    {f A : ℂ → ℂ} {X : ℝ → ℂ → ℂ} {a b c : ℂ} {t ε η C r T τ : ℝ} {n : ℕ}

theorem track (h : Schedule Ω φ K Q f A r C η T τ ε)
    (trace : Trace Ω φ L (η/2) A) (paths : Paths f J K T X)
    (hd : Q ⊆ D) (sub : D ⊆ L) (hε : ε ≤ r)
    (final : n * τ = T) :
    ∃ w, SmallList Ω φ L ε w ∧ (∀ x ∈ J, Keeps D w x) ∧
      ∀ x ∈ J, dist (run w x) (X T x) < ε := by
  obtain ⟨w,rfl,letters,prefixes⟩ := trace
  have pos := h.tolerance
  have small := h.small
  have close (x : ℂ) (hx : x ∈ J) (s : ℝ) (hs : s ∈ Set.Icc 0 T)
      (z : ℂ) (near : dist z (X s x) ≤ ε) : z ∈ D := by
    have cap := near.trans hε
    rw [dist_eq_norm] at cap
    exact hd (h.tube.near _ (paths.inside x hx s hs) z cap).1
  refine ⟨copies w n,(SmallList.mono letters (by linarith)).copies n,?_,?_⟩
  · intro x hx
    have init : x ∈ D :=
      close _ hx 0 ⟨le_rfl,paths.time.le⟩ _ (by rw [paths.start x hx,dist_self]; linarith)
    apply Keeps.copies init
    intro m hm u v eq
    have time := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) h.time.le).trans_eq final
    have hu := h.control paths hx time
    have he := (prefixes u v eq).2 _ (sub (hd hu.1))
    apply close x hx (m*τ) ⟨mul_nonneg (Nat.cast_nonneg _) h.time.le,time⟩
    refine (dist_triangle _ ((run w)^[m] x) _).trans ?_
    rw [dist_eq_norm,dist_eq_norm]
    linarith only [he,hu.2,small,pos]
  · intro x hx
    have near := (h.control paths hx final.le).2
    rw [final] at near
    rw [run_copies,dist_eq_norm]
    linarith only [near,pos,small]

theorem approximate_step (ctx : Surface Ω φ D L)
    (all : AllTraces Ω φ) (compact : IsCompact Q) (above : ∀ z ∈ Q, 0 < z.im)
    (hd : Q ⊆ D) (hη : 0 < η) (a b c : ℂ) :
    ∃ v : ℝ, 0 < v ∧ ∀ τ : ℝ, 0 < τ → τ ≤ v → ∃ A,
      Side Ω φ Q η τ (quadratic a b c) A ∧ Trace Ω φ L (η/2) A := by
  obtain ⟨P,close⟩ := quadratic_approx compact above (half_pos hη) a b c
  obtain ⟨v,hv,trial⟩ := (all P).synchronize ctx.ambient ctx.compact ctx.outer (half_pos hη)
  refine ⟨v,hv,?_⟩
  intro τ hτ hτ'
  obtain ⟨A,B,h⟩ := trial τ hτ hτ'
  refine ⟨A,?_,h.up.trace⟩
  apply (h.up.mono hτ.le (hd.trans ctx.guard) le_rfl).convert hτ (half_le_self hη.le)
  intro z hz
  exact (close z hz).trans (by linarith)

end CutOverlaps.History.Upper
end

/-! Quadratic flows on a prescribed upper arena, with one common compact guard. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

open HolomorphicOverlaps AnalyticOverlaps.Field

variable {ι : Type*} {Ω D L J K Q : Set ℂ} {φ : ι → ℂ → ℂ}
    {f A : ℂ → ℂ} {X : ℝ → ℂ → ℂ} {a b c : ℂ} {t ε η C r T τ : ℝ} {n : ℕ}

theorem flow (ctx : Surface Ω φ D L) (all : AllTraces Ω φ)
    (tube : FlowTube Ω K Q (quadratic a b c) r C)
    (hd : Q ⊆ D) (above : ∀ z ∈ Q, 0 < z.im)
    (paths : Paths (quadratic a b c) J K T X) : Reach Ω φ D L J (X T) := by
  intro δ hδ
  have hr := tube.radius
  let ε := min δ r
  have he : 0 < ε := by unfold ε; positivity
  have hC := tube.positive
  let η := min (ε/2) (min r (ε/2) / (2 * Real.exp (C*T)))
  have hη : 0 < η := by unfold η; positivity
  have total : 2 * η * Real.exp (C*T) ≤ min r (ε/2) := by
    rw [mul_comm 2,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨v,hv,step⟩ := approximate_step ctx all tube.compact above hd hη a b c
  obtain ⟨n,τ,_,hτ,τsmall,final⟩ := time_mesh paths.time
    (show 0 < min v (min (r/C) (η/C/C)) by positivity)
  obtain ⟨A,side,trace⟩ := step τ hτ (τsmall.trans (min_le_left _ _))
  obtain ⟨inside,error⟩ := le_min_iff.mp (τsmall.trans (min_le_right _ _))
  have sched : Schedule Ω φ K Q (quadratic a b c) A r C η T τ ε :=
    ⟨tube,side,hτ,hη,(le_div_iff₀' hC).mp inside,
      (le_div_iff₀' hC).mp ((le_div_iff₀' hC).mp error),min_le_left _ _,total⟩
  obtain ⟨w,letters,keeps,reads⟩ := track sched trace paths hd ctx.guard
    (min_le_right _ _) final
  exact ⟨w,letters.mono (min_le_left _ _),keeps,
    fun x hx => (reads x hx).trans_le (min_le_left _ _)⟩

theorem arena (ctx : Surface Ω φ D L) (all : AllTraces Ω φ) {p : ℂ} {R : ℝ}
    (pos : 0 < R) (hold : closedBall p R ⊆ D) (top : ∀ z ∈ closedBall p R, 0 < z.im) :
    Arena Ω φ D L p R := by
  have full : closedBall p R ⊆ D ∩ {z : ℂ | 0 < z.im} := fun z hz => ⟨hold hz,top z hz⟩
  obtain ⟨r,hr,buffer⟩ := (isCompact_closedBall p R).exists_cthickening_subset_open
    (ctx.inner.inter (isOpen_lt continuous_const Complex.continuous_im)) full
  let Q := cthickening r (closedBall p R)
  have compact : IsCompact Q := (isCompact_closedBall p R).cthickening
  have inside : Q ⊆ D := buffer.trans inter_subset_left
  refine ⟨ctx,pos,hold,?_⟩
  intro a b c T J K X hk paths
  have hol := quadratic_analytic a b c Q
  obtain ⟨M,bound⟩ := compact.exists_bound_of_continuousOn hol.continuousOn
  obtain ⟨N,rate⟩ := compact.exists_bound_of_continuousOn hol.deriv.continuousOn
  have small : K ⊆ Q := hk.trans (self_subset_cthickening _)
  let C := max 1 (max M N)
  have h : max M N ≤ C := le_max_right _ _
  have tube : FlowTube Ω K Q (quadratic a b c) r C := by
    refine ⟨compact,small,inside.trans (ctx.guard.trans ctx.outer),hr,le_max_left _ _,
      fun x hx => (bound x (small hx)).trans ((le_max_left _ _).trans h),?_⟩
    intro x hx y hy
    have hy' : y ∈ Q :=
      closedBall_subset_cthickening (hk hx) r (mem_closedBall.mpr (by rwa [dist_eq_norm]))
    refine ⟨hy',?_⟩
    exact ((convex_closedBall p R).cthickening r).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hol u hu).differentiableAt)
      (fun u hu => (rate u hu).trans ((le_max_right _ _).trans h))
      (small hx) hy'
  exact flow ctx all tube inside (fun z hz => (buffer hz).2) paths

end CutOverlaps.History.Upper
end

/-! Arbitrary upper disks have the full paired-action conclusion of the holomorphic disk theorem. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

open HolomorphicOverlaps AnalyticOverlaps.Field
variable {ι κ : Type*} {Ω D L Δ S E : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {a b : ℝ} {p q : ℕ → List ι} {i : ι}

/-- One compact guard and one coordinate are fixed before the open
disk or its labeled layout is chosen. -/
def Comparisons (κ : Type*) (Ω Δ : Set ℂ) (φ : ι → ℂ → ℂ) (H : ℂ → ℂ) : Prop :=
  ∃ L, IsCompact L ∧ closure (H '' Ω) ⊆ interior L ∧ L ⊆ H '' Δ ∧
    ∀ (z : ℂ) (r : ℝ) (A : Layout κ) (b : κ → κ),
      0 < r → closedBall z r ⊆ H '' Ω → (∀ w ∈ closedBall z r, 0 < w.im) → A.Room z r 0 →
      Involutive b → (∀ s, b s ≠ s) →
      DiskTheorem (H '' Δ) (fun i => rechart Δ H (φ i)) (H '' Ω) L A b z r

theorem actions (κ : Type*) [Finite κ] (i : ι) (dom : Neighborhood Ω Δ φ)
    (hol : ConformalMap Δ H) (live : Ω.Nonempty)
    (all : AllTraces (H '' Δ) (reindex Δ H φ)) : Comparisons κ Ω Δ φ H := by
  obtain ⟨L,hL,buffer,sub⟩ := dom.guard hol
  have gd : GuardDomain (H '' Δ) (H '' Ω) L (reindex Δ H φ) :=
    dom.guardDomain hol live hL buffer sub
  have ctx : Surface (H '' Δ) (reindex Δ H φ) (H '' Ω) L :=
    ⟨hol.image_open (Subset.refl _) dom.outer,hol.image_open dom.sub dom.domain,
      gd.inner,hL,sub,fun j => (gd.letters j).maps,gd.injective,gd.returns⟩
  refine ⟨L,hL,buffer,sub,?_⟩
  intro z r A b pos holder top room invol distinct
  have cell := arena ctx all pos holder top
  obtain ⟨e,he,ha,action⟩ := cell.disk_action i gd.letters room invol distinct
  refine ⟨e,he,ha,?_⟩
  intro ε hε
  filter_upwards [action ε hε] with m hm
  obtain ⟨W,c,hw⟩ := hm
  refine ⟨W,c,hw,?_⟩
  intro s a hmem
  have letter := hw.words s a hmem
  exact ⟨letter.denominator,letter.numerator,letter.analytic,letter.reverse,letter.injective,
    letter.injectiveRev,letter.left,letter.right,hw.small hε s a hmem⟩

end CutOverlaps.History.Upper
end

/-! One Koenigs chart supports an arbitrary upper disk over every sufficiently small tube. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

open HolomorphicOverlaps AnalyticOverlaps.Field
variable {ι κ : Type*} {Ω D L Δ S E : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {a b : ℝ} {p q : ℕ → List ι} {i : ι}

theorem disks (κ : Type*) [Finite κ] [Finite ι] (i : ι)
    (compact : IsCompact E) (convex : Convex ℝ E) (real : ∀ z ∈ E, z.im = 0)
    (inv : ∀ j, MapsTo (φ j) E E) (inner : E ⊆ S)
    (chart : Coordinate S H) (tube : ∀ j, TubeBranch S (φ j))
    (hb : (b:ℂ) ∈ E) (hne : ∃ z ∈ E, z ≠ (b:ℂ)) (hz : H b = 0)
    (lin : ∀ z ∈ S, H (φ i z) = (a:ℂ)*H z)
    (ha : 0 < |a|) (ha' : |a| < 1) (moves : ¬ ∀ j, φ j b = b)
    (exc : ¬ SimultaneouslyProjective E φ)
    (heq : ∀ j, (p j).length = (q j).length)
    (hlog : Tendsto (fun j => -Real.log (wordGap φ E (p j) (q j)) / (p j).length)
      atTop atTop) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∃ d > t,
      Neighborhood (thickening t E) (thickening d E) φ ∧
      Comparisons κ (thickening t E) (thickening d E) φ H := by
  have fast := fast_positive_gap compact.isBounded ⟨_,hb⟩ inv heq hlog
  filter_upwards [neighborhoods i tube chart.domain compact convex inner inv] with t info
  obtain ⟨pt,d,gt,dom,small⟩ := info
  have closed : IsCompact (closure (thickening d E)) :=
    compact.isBounded.thickening.isCompact_closure
  have inΩ : E ⊆ thickening t E := self_subset_thickening pt E
  have preserved (j) := (dom.letters j).maps
  have ch := chart.restrict (subset_closure.trans small) dom.outer
  rcases chart_alternative fast chart tube dom.outer dom.connected closed small preserved
      (inΩ.trans dom.sub) compact convex.isPreconnected real inv hb hne hz lin ha ha'
      moves with proj | motions
  · exfalso
    apply exc
    refine ⟨d,pt.trans gt,H,ch,preserved,?_⟩
    intro j
    obtain ⟨A,B,C,D,det,rule⟩ := proj j
    refine ⟨A,B,C,D,det,?_⟩
    intro z h
    have result := rule _ (mem_image_of_mem H h)
    rwa [reindex,ch.rechart_at _ h] at result
  exact ⟨pt,d,gt,dom,actions κ i dom ⟨ch.domain,ch.analytic,ch.regular,ch.injective⟩
    ⟨_,inΩ hb⟩ motions⟩

end CutOverlaps.History.Upper
end

/-! The real interval norm uses exactly the original words, with the leftmost map outermost. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

open HolomorphicOverlaps AnalyticOverlaps.Field
variable {ι κ : Type*} {Ω D L Δ S E : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {a b : ℝ} {p q : ℕ → List ι} {i : ι}

open Line
variable {f : ι → ℝ → ℝ} {x : ℝ}

def realWord (f : ι → ℝ → ℝ) (u : List ι) (x : ℝ) : ℝ := u.foldr f x

def supGap (f : ι → ℝ → ℝ) (u v : List ι) : ℝ :=
  sSup ((fun x => ‖realWord f v x - realWord f u x‖) '' Line.segment)

lemma real_restrict (sys : Interval f) (trace : Lift.Trace f φ Line.segment)
    (u : List ι) (hx : x ∈ Line.segment) :
    realWord f u x ∈ Line.segment ∧ AnalyticOverlaps.Field.word φ u.reverse x = (realWord f u x : ℂ) := by
  induction u with
  | nil => exact ⟨hx,rfl⟩
  | cons j w ih =>
    refine ⟨sys.forward j ih.1,?_⟩
    rw [List.reverse_cons,AnalyticOverlaps.Field.word_append,comp_apply,ih.2]
    exact trace.eq j _ ih.1

theorem supGap_eq (sys : Interval f) (trace : Lift.Trace f φ Line.segment) (u v : List ι) :
    wordGap φ (Lift.line Line.segment) u.reverse v.reverse = supGap f u v := by
  unfold wordGap supGap Lift.line
  rw [image_image]
  have eq : EqOn (fun x : ℝ => ‖AnalyticOverlaps.Field.word φ v.reverse x - AnalyticOverlaps.Field.word φ u.reverse x‖)
      (fun x => ‖realWord f v x - realWord f u x‖) Line.segment := by
    intro x hx
    dsimp only
    rw [(real_restrict sys trace u hx).2,(real_restrict sys trace v hx).2,
      ←Complex.ofReal_sub,Complex.norm_real]
  exact congrArg sSup (image_congr eq)

end CutOverlaps.History.Upper
end

/-! Restriction of the exceptional coordinate to the original interval. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

open HolomorphicOverlaps AnalyticOverlaps.Field
variable {ι κ : Type*} {Ω D L Δ S E : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {a b : ℝ} {p q : ℕ → List ι} {i : ι}

open Line
variable {f : ι → ℝ → ℝ} {x : ℝ}

theorem real_projective (sys : Interval f) (trace : Lift.Trace f φ Line.segment)
    (h : SimultaneouslyProjective (Lift.line Line.segment) φ) : Markers.Projective f := by
  obtain ⟨r,hr,H,ch,_,rules⟩ := h
  let g := fun x : ℝ => (H x).re
  have sub : Lift.line Line.segment ⊆ thickening r (Lift.line Line.segment) :=
    self_subset_thickening hr _
  have inside (x : ℝ) (hx : x ∈ Line.segment) := sub (mem_image_of_mem Complex.ofReal hx)
  have eq (x : ℝ) (hx : x ∈ Line.segment) : H x = (g x : ℂ) :=
    Complex.ext rfl ((ch.real _ (inside x hx)).trans (Complex.ofReal_im _).symm)
  refine ⟨g,fun x hx => (ch.analytic _ (inside x hx)).re_ofReal,?_,?_⟩
  · intro x hx
    have hd := (ch.analytic _ (inside x hx)).differentiableAt.hasDerivAt
    have ee : deriv g x = (deriv H x).re := hd.real_of_complex.deriv
    rw [ee]
    intro ez
    exact ch.regular _ (inside x hx) (Complex.ext ez
      (ch.real.deriv ch.domain ch.analytic x (inside x hx)))
  intro j
  obtain ⟨A,B,C,D,det,rule⟩ := rules j
  refine ⟨A,B,C,D,det,?_⟩
  intro x hx
  obtain ⟨den,identity⟩ := rule _ (inside x hx)
  rw [eq _ hx] at den identity
  rw [trace.eq j _ hx,eq _ (sys.forward j hx)] at identity
  constructor
  · intro e
    apply den
    exact_mod_cast e
  exact_mod_cast identity

end CutOverlaps.History.Upper
end

/-! An arbitrary chosen generator and all small tubes. No complex or infinitesimal data are required. -/

noncomputable section
open Set Metric Filter Topology Function
open scoped Classical
namespace CutOverlaps.History.Upper

open HolomorphicOverlaps AnalyticOverlaps.Field
variable {ι κ : Type*} {Ω D L Δ S E : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {a b : ℝ} {p q : ℕ → List ι} {i : ι}

open Line
variable {f : ι → ℝ → ℝ} {x : ℝ}

/-- Real-analytic interval disk theorem with actual positive products.
The generator to linearize is arbitrary and precedes all tube and disk choices. -/
theorem from_interval (κ : Type*) [Finite κ] [Finite ι] (i : ι)
    (sys : Interval f) (moves : ¬ ∃ x ∈ Line.segment, ∀ j, f j x = x)
    (exc : ¬ Markers.Projective f)
    (heq : ∀ j, (p j).length = (q j).length)
    (hlog : Tendsto (fun j => -Real.log (supGap f (p j) (q j)) / (p j).length)
      atTop atTop) :
    ∃ φ, Lift.Trace f φ Line.segment ∧
    ∃ S H, ∃ b a : ℝ, Lift.line Line.segment ⊆ S ∧ Coordinate S H ∧
      (∀ j, TubeBranch S (φ j)) ∧ (b:ℂ) ∈ Lift.line Line.segment ∧
      H b = 0 ∧ 0 < |a| ∧ |a| < 1 ∧ (∀ z ∈ S, H (φ i z) = (a:ℂ) * H z) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∃ d > t,
        Neighborhood (thickening t (Lift.line Line.segment))
          (thickening d (Lift.line Line.segment)) φ ∧
        Comparisons κ (thickening t (Lift.line Line.segment))
          (thickening d (Lift.line Line.segment)) φ H := by
  obtain ⟨φ,trace⟩ := Lift.trace sys.analytic
  have cc : IsCompact Line.segment := isCompact_Icc
  have cv : Convex ℝ Line.segment := convex_Icc _ _
  have live : (interior Line.segment).Nonempty := by
    rw [Line.segment,interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  obtain ⟨S,H,b,a,sub,chart,tube,hb,hz,ha,ha',lin⟩ :=
    real_chart i trace cc cv live cc cv (Subset.refl _) sys.forward sys.forward sys.slope
  refine ⟨φ,trace,S,H,b,a,sub,chart,tube,hb,hz,ha,ha',lin,?_⟩
  have other : ∃ z ∈ Lift.line Line.segment, z ≠ (b:ℂ) := by
    by_cases e : b = 0
    · exact ⟨((1:ℝ):ℂ),mem_image_of_mem _ endpoint,
        Complex.ofReal_injective.ne (by rw [e]; exact one_ne_zero)⟩
    exact ⟨((0:ℝ):ℂ),mem_image_of_mem _ origin,Complex.ofReal_injective.ne (Ne.symm e)⟩
  apply disks κ i (p := fun j => (p j).reverse) (q := fun j => (q j).reverse)
    (Lift.line_compact cc) (Lift.line_convex cv) Lift.line_real (trace.forward sys.forward)
    sub chart tube hb other hz lin ha ha' (fun fixed => trace.moves moves ⟨_,hb,fixed⟩)
    (fun h => exc (real_projective sys trace h))
  · intro j
    simpa only [List.length_reverse] using heq j
  simpa only [supGap_eq sys trace,List.length_reverse] using hlog

end CutOverlaps.History.Upper
end
