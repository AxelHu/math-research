import CutOverlaps.LinePeriodChart
import CutOverlaps.LineMultipliers

/-!
Necessity of the periodic tests for a common bi-Lipschitz
coordinate. The normalized value is constant on all powers,
even at an endpoint.
-/

noncomputable section
open Set Filter Topology Function MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Frame
open Components Dictionary Angles TestGeometry

variable {A : Type*} {f : A → ℝ → ℝ} {i j : A} {c : ℝ} (q : Frame f)

def Tagged (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ n, ∃ w : Path A, composeMaps f n w = P ∧ (multiply q.marker n w).ratio = a

theorem tagged_letter (k : A) : q.Tagged (f k) (q.radius k) :=
  ⟨1,fun _ => k,rfl,one_mul _⟩

variable [Nonempty A] {P Q : ℝ → ℝ} {a b : ℝ}

theorem tagged_product (p : q.Tagged P a) (p' : q.Tagged Q b) :
    q.Tagged (P ∘ Q) (a*b) := by
  obtain ⟨n,v,rfl,rfl⟩ := p
  obtain ⟨m,w,rfl,rfl⟩ := p'
  let t := place (block 0 n v) w
  have before : block 0 n t = block 0 n v := by
    unfold t
    rw [place,before_attach,read_extend]
  have after : block 0 m (shift n t) = block 0 m w := by
    rw [shifted,read_place]
  refine ⟨n+m,t,?_,?_⟩
  · rw [compose_add,maps_agree _ n before,maps_agree _ m after]
  rw [multiply_add,multiply_depends q.marker n before,multiply_depends q.marker m after]
  rfl

theorem tagged_power (k : A) (n : ℕ) :
    q.Tagged (f k)^[n] (q.radius k ^ n) := by
  induction n with
  | zero => exact ⟨0,fun _ => k,rfl,(pow_zero _).symm⟩
  | succ n ih =>
    rw [iterate_succ,pow_succ]
    exact q.tagged_product ih (q.tagged_letter k)

variable (d : Distortion.Data f segment)

include d in
theorem fixed_value (p : q.Tagged P a) (hc : c ∈ segment) (fixed : P c = c) :
    |deriv P c| = a := by
  obtain ⟨n,w,rfl,rfl⟩ := p
  have value := sub_eq_zero.mp (q.fixed_deviation d n w hc fixed)
  have eq := congrArg Real.exp value
  rw [Real.exp_log (derivative_pos d _ _ hc),Real.exp_log (multiply q.marker n w).pos,
    Real.norm_eq_abs] at eq
  exact eq

include d in
theorem test (hc : c ∈ segment) (fixed : f i c = c) (p : q.Tagged P a) :
    Repeated (f i) P c := by
  refine ⟨a,(Eventually.of_forall ?_).frequently⟩
  intro n
  have tag := q.tagged_product (q.tagged_power i n) p
  obtain ⟨l,w,eq,ratio⟩ := tag
  have cont : ContinuousOn (composeMaps f l w) segment :=
    fun _ hx => (d.derivative _ _ hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,fx⟩ := exists_mem_Icc_isFixedPt_of_mapsTo cont zero_le_one
    (compose_invariant d.forward l w)
  have hit : ((f i)^[n] ∘ P) x = x := eq ▸ fx.eq
  refine ⟨x,hx,hit,?_⟩
  rw [q.fixed_value d (q.tagged_letter i) hc fixed]
  exact q.fixed_value d ⟨l,w,eq,ratio⟩ hx hit

theorem tests [Fintype A] (sys : Interval f)
    (hc : c ∈ segment) (fixed : f i c = c) (j : A) (b : Frame f) : Tests f i j c := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  obtain ⟨r,_,_⟩ := Realized.unit_intrinsic sys.forward sys.analytic sys.slope
  have upper : ∀ i, ∀ x ∈ segment, ‖deriv (f i) x‖ < 1 :=
    fun i x hx => by rw [Real.norm_eq_abs]; exact (sys.slope i x hx).2
  obtain ⟨D⟩ := Distortion.analytic r.system isCompact_Icc (r.contains.trans r.system.sub)
    sys.forward sys.analytic upper
  intro k
  exact ⟨fun _ => b.test D hc fixed (b.tagged_letter k),
    fun _ => b.test D hc fixed (b.tagged_product (b.tagged_letter j) (b.tagged_letter k))⟩

end CutOverlaps.Line.Frame
