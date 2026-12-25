import CutOverlaps.RotationPrefix

/-! Transfer the estimates through unnormalized restrictions. A bounded
comparison may fail on a small part of a cylinder. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {B E : Set Ω} {g h : Ω → ℝ} {a : ℝ}

theorem mean_estimate (live : 0 < μ.real B)
    (ig : Integrable g μ) (ih : Integrable h μ)
    (cost : (∫ y in B, |g y-h y| ∂μ) ≤ μ.real B*a) :
    |Step.mean μ B g - Step.mean μ B h| ≤ a := by
  apply le_of_mul_le_mul_left _ live
  rw [← abs_of_nonneg live.le,←abs_mul,abs_of_nonneg live.le,mul_sub,
    weighted,weighted,←integral_sub ig.integrableOn ih.integrableOn]
  exact abs_integral_le_integral_abs.trans cost

theorem near_mean (mb : MeasurableSet B) (live : 0 < μ.real B)
    (ig : Integrable g μ) (ih : Integrable h μ) (near : ∀ y ∈ B, |g y-h y| ≤ a) :
    |Step.mean μ B g - Step.mean μ B h| ≤ a := by
  apply mean_estimate μ live ig ih
  rw [←smul_eq_mul,←setIntegral_const]
  exact setIntegral_mono_on (ig.sub ih).abs.integrableOn (integrable_const a) mb near

theorem edge_mean (mb : MeasurableSet B) (live : 0 < μ.real B)
    (ig : Integrable g μ) (ih : Integrable h μ)
    (bg : ∀ y, g y ∈ Icc 0 1) (bh : ∀ y, h y ∈ Icc 0 1)
    (me : MeasurableSet E) (cheap : μ.real (B ∩ E) ≤ μ.real B*a)
    (eq : ∀ y ∈ B, y ∉ E → g y = h y) :
    |Step.mean μ B g - Step.mean μ B h| ≤ a := by
  apply mean_estimate μ live ig ih
  have small : (∫ y in B, bit E y ∂μ) ≤ μ.real B * a := by
    rw [bit,setIntegral_indicator me]
    simpa only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one] using cheap
  refine le_trans (setIntegral_mono_on (ig.sub ih).abs.integrableOn
    ((integrable_const (1:ℝ)).indicator me).integrableOn mb ?_) small
  intro y hy
  by_cases hit : y ∈ E
  · rw [Set.indicator_of_mem hit]
    exact abs_le.mpr ⟨by linarith only [(bg y).1,(bh y).2],by linarith only [(bg y).2,(bh y).1]⟩
  rw [Set.indicator_of_notMem hit,eq y hy hit,sub_self,abs_zero]

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! Recenter a constrained word at its terminal letter, keeping the
coding tail free. The common suffix is a literal past atom. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {X : Path A} {n L : ℕ} {a β : ℝ}
    {P Q C F : Cells (Path A)} {E : Set (Path A)}
    {g h f t : Path A → ℝ}

def cylinder (n : ℕ) (X : Path A) := (words A n).atPoint (Probe.past n X)

theorem cylinder_eq (n : ℕ) (X : Path A) :
    cylinder n X = shift n ⁻¹' (Grid.past A n).atPoint X := by
  have a := Windows.history_shift 0 n (Probe.past n X)
  rw [PrefixReport.zero_history,zero_add,Probe.past,Probe.collapse,neg_add_cancel,
    MobiusOverlaps.Cuts.shift_zero,id_eq] at a
  exact a

theorem shift_mean (n : ℕ) (X : Path A) (it : Integrable g p.law) :
    Step.mean p.law (cylinder n X) (fun y => g (shift n y)) =
      Step.mean p.law ((Grid.past A n).atPoint X) g := by
  have mh := (Grid.past A n).meas X
  rw [Step.mean,cylinder_eq,Windows.shift_set p _ mh it,p.shift_measure mh]
  rfl

theorem same_terminal {Y : Path A}
    (last : block 0 L (Probe.past L X) = block 0 L (Probe.past L Y)) :
    (Grid.past A L).atPoint X = (Grid.past A L).atPoint Y :=
  (Grid.past A L).stable last

def cutoff (β : ℝ) := min β (Forecast.threshold β)

theorem cutoff_pos (pb : 0 < β) : 0 < cutoff β :=
  lt_min pb (Forecast.threshold_pos pb)

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! The true fine test can first be averaged given its coarse cell,
then transported to the common predicted statistic on a discretized
tail. The total error is explicit. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {X : Path A} {n L : ℕ} {a β : ℝ}
    {P Q C F : Cells (Path A)} {E : Set (Path A)}
    {g h f t : Path A → ℝ}

theorem transfer (pb : 0 < β) (small : β ≤ 1)
    (fit : PrefixReport.retained p F C E (cutoff β) (cylinder n X)) (me : MeasurableSet E)
    (fg : F.Known g) (bg : ∀ y, g y ∈ Icc 0 1)
    (fh : Q.Known h) (ft : Q.Known t) (bt : ∀ y, t y ∈ Icc 0 1)
    (near : ∀ y ∈ cylinder n X, |g y - h (shift n y)| ≤ 3*β)
    (matchC : ∀ y ∈ cylinder n X, y ∉ E → forecast p.law C g y = t (shift n y)) :
    let H := (Grid.past A n).atPoint X
    |Step.mean p.law H h - Step.mean p.law H t| ≤ 5*β := by
  have m : MeasurableSet (cylinder n X) := (words A n).meas _
  have live := fit.1
  have p1 := fit.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) live.le)
  have p2 := fit.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) live.le)
  have g1 := Forecast.accuracy p.law m live pb small p1 fg bg
  have a := near_mean p.law m live (fg.integrable p.law)
    ((shift_preserving p n).integrable_comp_of_integrable (fh.integrable p.law)) near
  have b := edge_mean p.law m live ((Forecast.known p.law C g).integrable p.law)
    ((shift_preserving p n).integrable_comp_of_integrable (ft.integrable p.law))
    (Forecast.range p.law C (fg.integrable p.law) bg) (fun y => bt (shift n y)) me p2 matchC
  dsimp only
  rw [←shift_mean p n X (fh.integrable p.law),←shift_mean p n X (ft.integrable p.law)]
  change |Step.mean p.law (cylinder n X) (h ∘ shift n) -
    Step.mean p.law (cylinder n X) (t ∘ shift n)| ≤ 5*β
  refine abs_le.mpr ?_
  obtain ⟨gl,gr⟩ := abs_le.mp g1
  obtain ⟨al,ar⟩ := abs_le.mp a
  obtain ⟨bl,br⟩ := abs_le.mp b
  constructor <;> linarith only [gl,gr,al,ar,bl,br]

theorem retained_mean (reg : regular p.law Q (Grid.past A L) (Grid.past A n) β X)
    (fh : Q.Known h) (bh : ∀ y, h y ∈ Icc 0 1)
    (ft : Q.Known t) (bt : ∀ y, t y ∈ Icc 0 1)
    (it : Integrable f p.law) (snap : ∀ y, |f y - h y| ≤ β)
    (cmp : let H := (Grid.past A n).atPoint X
      |Step.mean p.law H h - Step.mean p.law H t| ≤ 5*β)
    (live : 0 < p.law.real ((Grid.past A L).atPoint X)) :
    let H := (Grid.past A L).atPoint X
    |Step.mean p.law H f - Step.mean p.law H t| ≤ 8*β := by
  have c := near_mean p.law ((Grid.past A L).meas X) live it (fh.integrable p.law)
    (fun y _ => snap y)
  obtain ⟨a,b⟩ := abs_le.mp (reg.2 h fh bh)
  obtain ⟨d,e⟩ := abs_le.mp (reg.2 t ft bt)
  obtain ⟨u,v⟩ := abs_le.mp c
  obtain ⟨l,r⟩ := abs_le.mp cmp
  refine abs_le.mpr ?_
  constructor <;> linarith only [a,b,d,e,u,v,l,r]

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! The actual prefix acts by an ambient invertible similarity. The
ordered application matches the stationary change of cut. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}

def coeff (s : A → RatioMark K) (n : ℕ) (X : Path A) :=
  multiply s n (Probe.past n X)

def encode (s : A → RatioMark K) (c : A → Space K) (n : ℕ) (X : Path A) (y : Space K) :=
  Natural.B s c n (Probe.past n X) + (coeff s n X).act y

def decode (s : A → RatioMark K) (c : A → Space K) (n : ℕ) (X : Path A) (y : Space K) :=
  (coeff s n X).unitaryPart.symm ((coeff s n X).ratio⁻¹ •
    (y - Natural.B s c n (Probe.past n X)))

theorem encode_decode (y : Space K) : encode s c n X (decode s c n X y) = y := by
  rw [encode,decode,RatioMark.act_unitary,LinearIsometryEquiv.apply_symm_apply,
    smul_inv_smul₀ (coeff s n X).pos.ne']
  abel

theorem encoded_dist (s : A → RatioMark K) (c : A → Space K) (n : ℕ) (X : Path A)
    (y z : Space K) :
    dist (encode s c n X y) (encode s c n X z) = (coeff s n X).ratio * dist y z := by
  rw [encode,encode,dist_add_left,RatioMark.metric]

theorem scaled (s : A → RatioMark K) (c : A → Space K) (n : ℕ) (X : Path A)
    (y : Space K) :
    encode s c n X y = (coeff s n X).ratio •
      (Record.displacement s c n (Probe.past n X) + (coeff s n X).unitaryPart y) := by
  rw [encode,Record.displacement,RatioMark.act_unitary,smul_add,coeff,
    smul_inv_smul₀ (multiply s n (Probe.past n X)).pos.ne']

variable (r : ClockRange s) (norm : Layout.normalized s c)
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem constrained {w : Path A} (hw : w ∈ cylinder n X) :
    Natural.code r norm w = encode s c n X (Natural.code r norm (shift n w)) := by
  change block 0 n w = block 0 n (Probe.past n X) at hw
  rw [Past.split_code r norm n w,Natural.same_translation hw,multiply_depends s n hw]
  rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem chosen [Nonempty A] (n : ℕ) (X w : Path A) :
    Natural.code r norm (Probe.glued n (Probe.past n X) X w) =
      encode s c n X (Natural.code r norm w) := by
  rw [Past.split_code r norm n, Natural.same_translation (Probe.head n _ _ _),
    multiply_depends s n (Probe.head n _ _ _),
    future_equal r norm (Probe.tail_letter n (Probe.past n X) X w)]
  rfl

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! In the original ambient space, a small angular difference on the
visible quotient yields a single translation of the physical tail. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}
variable (r : ClockRange s) (norm : Layout.normalized s c) {V : Plane K}

def Aligned (n : ℕ) (X Y : Path A) (d : ℕ) (β : ℝ) (z : Space K) :=
  ∀ w : Path A, dist (encode s c n Y (Natural.code r norm w))
    (encode s c n X (Natural.code r norm w + z)) ≤ (coeff s n X).ratio * (β*period d)

theorem aligned_self (pb : 0 < β) : Aligned r norm n X X d β 0 := by
  intro w
  rw [add_zero,dist_self]
  exact mul_nonneg (coeff s n X).pos.le (mul_nonneg pb.le (period_pos _).le)

def offset (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n : ℕ) (X Y : Path A) :=
  (coeff s n X).unitaryPart.symm
    (Probe.drift s c V n (Probe.past n Y) - Probe.drift s c V n (Probe.past n X))

theorem offset_norm (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n : ℕ) (X Y : Path A) :
    ‖offset s c V n X Y‖ = Probe.displacement s c V n X Y := by
  rw [offset,LinearIsometryEquiv.norm_map,Probe.displacement,dist_comm,dist_eq_norm]

theorem drift_visible (v : invariant s V) (n : ℕ) (x : Path A) :
    Record.displacement s (offsets c V) n x = Probe.drift s c V n x := by
  rw [Probe.drift_scale,Record.displacement,Natural.B,Natural.B,Affine.point,Affine.point,
    affine_prefix v,map_zero]

theorem projected_spin (v : invariant s V) (n : ℕ) (X w : Path A) :
    (coeff s n X).unitaryPart (Natural.code r (normalized norm V) w) =
      Probe.spin V (coeff s n X) (Natural.code r norm w) := by
  rw [←projected_code r norm v w,coeff,Probe.rotate v]

theorem from_angle (v : invariant s V)
    (same : (coeff s n X).ratio = (coeff s n Y).ratio)
    (near : ∀ e, ‖e‖ ≤ 1 → Probe.angle s V n X Y e ≤ β*period d) :
    Aligned r (normalized norm V) n X Y d β (offset s c V n X Y) := by
  intro w
  rw [scaled,scaled,←same,dist_smul₀,Real.norm_of_nonneg (coeff s n X).pos.le]
  apply mul_le_mul_of_nonneg_left _ (coeff s n X).pos.le
  rw [drift_visible v,drift_visible v,map_add,offset,LinearIsometryEquiv.apply_symm_apply,
    projected_spin r norm v,projected_spin r norm v]
  let x := Probe.drift s c V n (Probe.past n X)
  let y := Probe.drift s c V n (Probe.past n Y)
  have rearrange (a : Space K) : x + (a+(y-x)) = y+a := by abel
  rw [rearrange,dist_add_left,dist_comm]
  exact near _ (code_bound r norm w)

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! Fix representatives before defining the bounded statistics. They
are genuine finite observables even for points on grid boundaries. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast

section
variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]

def pick (S : Set Ω) := if h : S.Nonempty then h.choose else Classical.arbitrary Ω

def rep (Q : Cells Ω) (x : Ω) := pick (Q.atPoint x)

theorem rep_mem (Q : Cells Ω) (x : Ω) : rep Q x ∈ Q.atPoint x := by
  have h : (Q.atPoint x).Nonempty := ⟨x,Q.mem x⟩
  rw [rep,pick,dif_pos h]
  exact h.choose_spec

theorem sample (Q : Cells Ω) (g : Ω → ℝ) : Q.Known (fun x => g (rep Q x)) := by
  intro x y hy
  simp only [rep,Q.stable hy]
end

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}
variable (r : ClockRange s) (norm : Layout.normalized s c) {V : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) {Q C F : Cells (Path A)} {T : Finset (Axis K)} (h : detects T) {θ : ℝ}

def physical (n : ℕ) (X : Path A) (F : Cells (Path A)) (f : Porosity.Test K d) (w : Path A) :=
  f.value (decode s c n X (Natural.code r norm (rep F w)))

def projected (Q : Cells (Path A)) (f : Porosity.Test K d) (z : Space K) (w : Path A) :=
  f.value (Natural.code r norm (rep Q w) + z)

def response (n : ℕ) (X : Path A) (C Q : Cells (Path A)) (g : Path A → ℝ) (w : Path A) :=
  Forecast.forecast p.law C g (Probe.glued n (Probe.past n X) X (rep Q w))

def precise (Q : Cells (Path A)) (d : ℕ) (β : ℝ) :=
  ∀ w, dist (Natural.code r norm w) (Natural.code r norm (rep Q w)) ≤ β*period d

omit [MeasurableSingletonClass A] [Fintype A] in
theorem precise_mono (ok : precise r norm Q k β) (pb : 0 < β) (le : d ≤ k) :
    precise r norm Q d β := fun w =>
  (ok w).trans (mul_le_mul_of_nonneg_left (tolerance_anti (Nat.cast_le.mpr le)) pb.le)

include h in
theorem precise_report {β : ℝ} (pb : 0 < β) (k : ℕ) :
    ∃ Q, precise r norm Q k β := by
  have fine : ∃ l : ℕ, 2 * period l ≤ β*period k := by
    have pos := mul_pos pb (period_pos k)
    have a : Tendsto (fun l : ℕ => 2 * period l) atTop (𝓝 0) := by
      simpa only [mul_zero] using Ball.periods_zero.const_mul (2:ℝ)
    obtain ⟨l,hl⟩ := (a.eventually_lt_const pos).exists
    exact ⟨l,hl.le⟩
  obtain ⟨l,hl⟩ := fine
  exact ⟨(readings r norm T).cell 0 l,fun w =>
    (Windows.width_atlas r norm h (rep_mem _ w)).trans hl⟩

omit [MeasurableSingletonClass A] [Fintype A] in
theorem sample_error (fine : precise r norm Q d β) (f : Porosity.Test K d) (z : Space K)
    (w : Path A) :
    |f.value (Natural.code r norm w + z) - projected r norm Q f z w| ≤ β := by
  apply (f.close _ _).trans
  rw [dist_add_right]
  refine (mul_le_mul_of_nonneg_left (fine w) (by positivity)).trans ?_
  rw [mul_left_comm,TestGeometry.cancel_period,mul_one]

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! Invert the first similarity after reading a fine cell. There are
three contributions: cell diameter, angular error, tail mesh. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}
variable (r : ClockRange s) (norm : Layout.normalized s c) {V : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) {Q C F : Cells (Path A)} {T : Finset (Axis K)} (h : detects T) {θ : ℝ}

variable {w : Path A}

theorem compare (matchY : Aligned r norm n X Y d β z)
    (fine : precise r norm Q d β) (hw : w ∈ cylinder n Y) :
    dist (Natural.code r norm w)
      (encode s c n X (Natural.code r norm (rep Q (shift n w)) + z)) ≤
        (coeff s n X).ratio * (2*β*period d) := by
  let u := shift n w
  rw [constrained r norm hw]
  refine le_trans (dist_triangle _ (encode s c n X (Natural.code r norm u + z)) _) ?_
  rw [encoded_dist,dist_add_right]
  have a := mul_le_mul_of_nonneg_left (fine u) (coeff s n X).pos.le
  change dist (encode s c n Y (Natural.code r norm u)) _ + _ ≤ _
  linarith only [matchY u,a]

include h in
theorem fine_distance (matchY : Aligned r norm n X Y d β z)
    (fine : precise r norm Q d β) (hw : w ∈ cylinder n Y)
    (scale : 2*period k ≤ (coeff s n X).ratio * (β*period d)) (θ : ℝ) :
    dist (decode s c n X (Natural.code r norm (rep ((readings r norm T).cell θ k) w)))
      (Natural.code r norm (rep Q (shift n w)) + z) ≤ 3*β*period d := by
  apply le_of_mul_le_mul_left _ (coeff s n X).pos
  rw [←encoded_dist,encode_decode]
  refine le_trans (dist_triangle _ (Natural.code r norm w) _) ?_
  rw [dist_comm _ (Natural.code r norm w)]
  have a := (Windows.width_atlas r norm h
    (rep_mem ((readings r norm T).cell θ k) w)).trans scale
  linarith only [a,compare r norm matchY fine hw]

include h in
theorem fine_statistic (matchY : Aligned r norm n X Y d β z)
    (fine : precise r norm Q d β) (hw : w ∈ cylinder n Y)
    (scale : 2*period k ≤ (coeff s n X).ratio * (β*period d)) (θ : ℝ) (f : Porosity.Test K d) :
    |physical r norm n X ((readings r norm T).cell θ k) f w -
      projected r norm Q f z (shift n w)| ≤ 3*β := by
  apply (f.close _ _).trans
  refine (mul_le_mul_of_nonneg_left (fine_distance r norm h matchY fine hw scale θ)
    (by positivity)).trans ?_
  rw [mul_left_comm,TestGeometry.cancel_period,mul_one]

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! On the complement of the enlarged boundary strips, representatives
of the common suffix predict exactly the same conditional coarse mean. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}
variable (r : ClockRange s) (norm : Layout.normalized s c) {V : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) {Q C F : Cells (Path A)} {T : Finset (Axis K)} (h : detects T) {θ : ℝ}
variable {w : Path A}

theorem coarse_distance (matchY : Aligned r norm n X Y d β z)
    (fine : precise r norm Q d β) (hw : w ∈ cylinder n Y)
    (small : β ≤ 1) (pm : 0 ≤ M) (short : ‖z‖ ≤ M*period d)
    (scale : (coeff s n X).ratio * period d ≤ period k) :
    dist (Natural.code r norm w)
      (Natural.code r norm (Probe.glued n (Probe.past n X) X (rep Q (shift n w)))) ≤
        (M+2)*period k := by
  let t := Natural.code r norm (rep Q (shift n w))
  rw [chosen r norm]
  refine le_trans (dist_triangle _ (encode s c n X (t+z)) _) ?_
  rw [encoded_dist,dist_comm (t+z),dist_self_add_right]
  have a := compare r norm matchY fine hw
  have b := mul_le_mul_of_nonneg_left short (coeff s n X).pos.le
  have c := mul_le_mul_of_nonneg_left small
    (mul_nonneg (coeff s n X).pos.le (period_pos d).le)
  have e := mul_le_mul_of_nonneg_left scale (show 0 ≤ M+2 by positivity)
  linarith only [a,b,c,e]

include h in
theorem common (matchY : Aligned r norm n X Y d β z)
    (fine : precise r norm Q d β) (hw : w ∈ cylinder n Y)
    (small : β ≤ 1) (pm : 0 ≤ M) (short : ‖z‖ ≤ M*period d)
    (scale : (coeff s n X).ratio * period d ≤ period (j+b))
    (far : w ∉ PrefixReport.edge (readings r norm T) (M+2) j b θ)
    (g : Path A → ℝ) :
    Forecast.forecast p.law ((readings r norm T).cell θ j) g w =
      response p n X ((readings r norm T).cell θ j) Q g (shift n w) := by
  symm
  refine Forecast.known _ _ _ _ _ ?_
  apply (readings r norm T).cell_iff.mpr
  intro i
  symm
  apply Phase.no_edge (r:=(M+2)*period (j+b))
  · exact fun hnear => far (mem_iUnion.mpr ⟨i,hnear⟩)
  exact ((MetricCode.view r norm h).upper _ _ i).trans
    (coarse_distance r norm matchY fine hw small pm short scale)

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! Transfer a bounded Lipschitz test to one common predictor on the
finite suffix. The same right-hand quantity will be used at both ends. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}
variable (r : ClockRange s) (norm : Layout.normalized s c) {V : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) {Q C F : Cells (Path A)} {T : Finset (Axis K)} (h : detects T) {θ : ℝ}

def Ready (s : A → RatioMark K) (n : ℕ) (X : Path A) (j b d : ℕ) (β : ℝ) :=
  2*period (j+2*b) ≤ (coeff s n X).ratio * (β*period d) ∧
    (coeff s n X).ratio * period d ≤ period (j+b)

def prepared (g : Coding A ↥T) (n : ℕ) (Y : Path A) (j b : ℕ) (θ β M : ℝ) :=
  PrefixReport.retained p (g.cell θ (j+2*b)) (g.cell θ j)
    (PrefixReport.edge g (M+2) j b θ) (cutoff β) (cylinder n Y)

def prediction (T : Finset (Axis K)) (n : ℕ) (X : Path A) (j b : ℕ) (θ : ℝ)
    (Q : Cells (Path A)) (f : Porosity.Test K d) :=
  response p n X ((readings r norm T).cell θ j) Q
    (physical r norm n X ((readings r norm T).cell θ (j+2*b)) f)

include h in
theorem bridge (pb : 0 < β) (small : β ≤ 1) (pm : 0 ≤ M)
    (matchY : Aligned r norm n X Y d β z)
    (short : ‖z‖ ≤ M*period d) (fine : precise r norm Q d β)
    (scale : Ready s n X j b d β)
    (fit : prepared p (readings r norm T) n Y j b θ β M)
    (reg : Forecast.regular p.law Q (Grid.past A L) (Grid.past A n) β Y)
    (live : 0 < p.law.real ((Grid.past A L).atPoint Y))
    (f : Porosity.Test K d) :
    let H := (Grid.past A L).atPoint Y
    |Step.mean p.law H (fun w => f.value (Natural.code r norm w + z)) -
      Step.mean p.law H (prediction r norm p T n X j b θ Q f)| ≤ 8*β := by
  let F := (readings r norm T).cell θ (j+2*b)
  let C := (readings r norm T).cell θ j
  let g := physical r norm n X F f
  let t := prediction r norm p T n X j b θ Q f
  let u := projected r norm Q f z
  have fg : F.Known g := sample F (fun w => f.value (decode s c n X (Natural.code r norm w)))
  have bg : ∀ y, g y ∈ Icc 0 1 := fun _ => f.range _
  have ft : Q.Known t := sample Q (fun w => Forecast.forecast p.law C g
    (Probe.glued n (Probe.past n X) X w))
  have bt : ∀ y, t y ∈ Icc 0 1 := fun _ => Forecast.range p.law C (fg.integrable p.law) bg _
  have fu : Q.Known u := sample Q (fun w => f.value (Natural.code r norm w + z))
  refine retained_mean p reg fu (fun _ => f.range _) ft bt
    (f.integrable p.law ((Natural.measurable r norm).add measurable_const))
    (sample_error r norm fine f z) ?_ live
  refine transfer p pb small fit (edge_meas _ _ _ _ _) fg bg fu ft bt ?_ ?_
  · exact fun _ hw => fine_statistic r norm h matchY fine hw scale.1 θ f
  exact fun _ hw far => common r norm p h matchY fine hw small pm short scale.2 far g

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! The two words with a common suffix induce approximate translation
invariance of the same conditional law for all bounded fine tests. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}
variable (r : ClockRange s) (norm : Layout.normalized s c) {V : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) {Q C F : Cells (Path A)} {T : Finset (Axis K)} (h : detects T) {θ : ℝ}

def stable (Q : Cells (Path A)) (β : ℝ) (L : ℕ) (G : Set (Path A)) :=
  ∀ X ∉ G, ∀ n ≥ L, Forecast.regular p.law Q (Grid.past A L) (Grid.past A n) β X

omit [Nonempty A] in
theorem suffix (Q : Cells (Path A)) (pb : 0 < β) (small : β ≤ 1) {γ : ℝ} (pg : 0 < γ) :
    ∃ L : ℕ, ∃ G, MeasurableSet G ∧ p.law.real G ≤ γ ∧ stable p Q β L G :=
  Forecast.posterior p.law Q (Grid.past A) (fun _ _ le => Grid.past_refines le) pb small pg

include h in
theorem forces_flat {ε : ℝ} (pb : 0 < β) (small : β ≤ 1) (pm : 0 ≤ M) (budget : 16*β ≤ ε)
    (matchY : Aligned r norm n X Y d β z) (short : ‖z‖ ≤ M*period d)
    (last : block 0 L (Probe.past L X) = block 0 L (Probe.past L Y))
    (fine : precise r norm Q d β) (scale : Ready s n X j b d β)
    (left : prepared p (readings r norm T) n X j b θ β M)
    (right : prepared p (readings r norm T) n Y j b θ β M)
    (rx : Forecast.regular p.law Q (Grid.past A L) (Grid.past A n) β X)
    (ry : Forecast.regular p.law Q (Grid.past A L) (Grid.past A n) β Y)
    (live : 0 < p.law.real ((Grid.past A L).atPoint X)) :
    Porosity.flat (ProbabilityTheory.cond p.law ((Grid.past A L).atPoint X))
      (Natural.code r norm) d z ε := by
  intro f
  have eq := same_terminal last
  have a := bridge r norm p h pb small pm (aligned_self r norm pb)
    (by rw [norm_zero]; exact mul_nonneg pm (period_pos _).le) fine scale left rx live f
  have b' := bridge r norm p h pb small pm matchY short fine scale right ry (by rwa [←eq]) f
  simp only [add_zero,Forecast.mean_cond] at a
  simp only [←eq,Forecast.mean_cond] at b'
  linarith only [(abs_le.mp a).2,(abs_le.mp b').1,budget]

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! Relative depths for crossing an arbitrary real threshold. The
integer guard absorbs one floor operation and one clock overshoot. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}
variable (r : ClockRange s)

def overhead := ⌈r.hi⌉₊+1

def start (P : ℝ) := ⌊P⌋₊ + overhead r

def depth (b i : ℕ) := overhead r + 2*b*i + b

theorem enough (P : ℝ) : P+r.hi ≤ start r P := by
  unfold start overhead
  push_cast
  linarith only [Nat.lt_floor_add_one P,Nat.le_ceil r.hi]

theorem depth_le {i N : ℕ} (h : i < N) : depth r b i ≤ depth r b N := by
  unfold depth
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.le) _) _

theorem fit_fine (pb : 0 < β) :
    ∀ᶠ b : ℕ in atTop, 2*period b ≤ β*period (overhead r) := by
  have t : Tendsto (fun b : ℕ => 2 * period b) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul (2:ℝ)
  exact (t.eventually_lt_const (mul_pos pb (period_pos _))).mono fun _ h => h.le

theorem long_enough {P : ℝ} (past : r.hi * L ≤ P) (time : P ≤ rear s X n) : L ≤ n := by
  have up : rear s X n ≤ r.hi*n := (Natural.duration r n (Probe.past n X)).2
  exact Nat.cast_le.mp (le_of_mul_le_mul_left (past.trans (time.trans up))
    (r.positive.trans_le r.ordered))

theorem aligned_scales {i : ℕ} {P : ℝ} (pos : 0 ≤ P)
    (guard : 2*period b ≤ β*period (overhead r))
    (time : rear s X n ∈ Icc P (P+r.hi)) :
    Ready s n X (start r P+2*b*i) b (depth r b i) β := by
  let J := start r P+2*b*i
  let d := depth r b i
  have slot : J+b = ⌊P⌋₊ + d := by unfold J d start depth; omega
  have eq : (coeff s n X).ratio = tolerance (rear s X n) :=
    Probe.ratio_time s _ _
  have upper : (coeff s n X).ratio ≤ period ⌊P⌋₊ := by
    rw [eq]
    exact tolerance_anti ((Nat.floor_le pos).trans time.1)
  have lower : period (start r P) ≤ (coeff s n X).ratio := by
    rw [eq]
    exact tolerance_anti (time.2.trans (enough r P))
  have nn : 0 ≤ β := nonneg_of_mul_nonneg_left
    ((mul_nonneg (by norm_num) (period_pos b).le).trans guard) (period_pos _)
  change Ready s n X J b d β
  constructor
  · rw [show J+2*b = J+b+b by omega,slot,Angles.period_add,Angles.period_add]
    have a := mul_le_mul_of_nonneg_left guard
      (mul_nonneg (period_pos ⌊P⌋₊).le (period_pos d).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lower (mul_nonneg nn (period_pos d).le))
    rw [start,Angles.period_add]
    linarith only [a]
  rw [slot,Angles.period_add]
  exact mul_le_mul_of_nonneg_right upper (period_pos _).le

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! Three exceptional sets suffice: posterior stability, short-window
prediction and the fibre test. None is chosen from the pair of endpoints. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}
variable (r : ClockRange s) (norm : Layout.normalized s c) {V : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) {Q C F : Cells (Path A)} {T : Finset (Axis K)} (h : detects T) {θ : ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem same_duration (same : (coeff s n X).ratio = (coeff s n Y).ratio) :
    rear s Y n = rear s X n := by
  unfold rear front
  rw [←RatioMark.cost_word,←RatioMark.cost_word]
  exact congrArg bits same.symm

include h in
theorem exclude {ε P : ℝ} {i : ℕ} {G₁ G₂ G₃ : Set (Path A)}
    (v : invariant s V) (pb : 0 < β) (small : β ≤ 1) (pm : 0 ≤ M) (budget : 16*β ≤ ε)
    (pos : 0 ≤ P) (past : r.hi*L ≤ P)
    (guard : 2*period b ≤ β*period (overhead r))
    (fine : precise r (normalized norm V) Q (depth r b i) β)
    (st : stable p Q β L G₁)
    (fit : approved r p (readings r (normalized norm V) T) P (M+2) (cutoff β)
      (start r P + 2*b*i) b θ G₂)
    (det : Porosity.detectable r (normalized norm V) p m M ε (depth r b i) L G₃) :
    Probe.excludes r c V P (depth r b i) L m M β (G₁ ∪ G₂ ∪ G₃) := by
  intro X Y n time last same gap near
  by_contra! bad
  have hx : X ∉ G₁ := fun a => bad.1 (Or.inl (Or.inl a))
  have hy : Y ∉ G₁ := fun a => bad.2 (Or.inl (Or.inl a))
  have wx : X ∉ G₂ := fun a => bad.1 (Or.inl (Or.inr a))
  have wy : Y ∉ G₂ := fun a => bad.2 (Or.inl (Or.inr a))
  have tx : X ∉ G₃ := fun a => bad.1 (Or.inr a)
  have late := long_enough r past time.1
  let z := offset s c V n X Y
  have size : ‖z‖ ∈ Icc (m*period (depth r b i)) (M*period (depth r b i)) := by
    rw [show ‖z‖ = Probe.displacement s c V n X Y from offset_norm _ _ _ _ _ _]
    exact gap
  have other : rear s Y n ∈ Icc P (P+r.hi) := by rw [same_duration same]; exact time
  obtain ⟨live,test⟩ := det X tx
  apply test z size
  exact forces_flat r (normalized norm V) p h pb small pm budget
    (from_angle r norm v same near) size.2 last fine (aligned_scales r pos guard time)
    (fit X wx n time) (fit Y wy n other) (st X hx n late) (st Y hy n late) live

end Alignment
end CutOverlaps.Dictionary.MetricCode
end

/-! Endpoint jump exclusion and the resulting annular cover, derived
from the strict larger-kernel gaps on the actual projected system.
This uses neither a sublinear rotational rate nor a mixing constant. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Alignment
open Reverse PrefixReport Forecast
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {X Y : Path A} {n L d j b k : ℕ} {z : Space K} {m M β : ℝ}
variable (r : ClockRange s) (norm : Layout.normalized s c) {V : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) {Q C F : Cells (Path A)} {T : Finset (Axis K)} (h : detects T) {θ : ℝ}

theorem jumps (hp : p.Positive) (v : invariant s V) (high : strictAbove r norm p V) :
    Probe.jumps r c V p := by
  intro m pm M pM γ pg
  let η := γ/3
  have pe : 0 < η := div_pos pg (by norm_num)
  have gap := fun _ : 1 ≤ dim r (normalized norm V) p => strict r norm p v high
  obtain ⟨ε,pos,det⟩ := Porosity.of_strict r (normalized norm V) p hp gap (M:=M) pm pe
  obtain ⟨J,hJ⟩ := eventually_atTop.mp det
  let β := min (ε/16) 1
  have pb : 0 < β := lt_min (by positivity) zero_lt_one
  have small : β ≤ 1 := min_le_right _ _
  have budget : 16*β ≤ ε := by linarith only [show β ≤ ε/16 from min_le_left _ _]
  obtain ⟨T,h⟩ := finite_directions K
  have clean := PrefixReport.of_strict r (normalized norm V) p h hp gap
    (M+2) (cutoff_pos pb) pe
  obtain ⟨b,⟨N,_,phase⟩,guard,large⟩ :=
    (clean.and ((fit_fine r pb).and (eventually_ge_atTop J))).exists
  obtain ⟨Q,prec⟩ := precise_report r (normalized norm V) h pb (depth r b N)
  obtain ⟨L,A₁,m₁,c₁,st⟩ := suffix p Q pb small pe
  refine ⟨β,pb,L,depth r b N,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (r.hi*L)] with P hn hl
  obtain ⟨θ,i,hi,A₂,m₂,c₂,fit⟩ := phase P (start r P) (enough r P)
  have le : depth r b i ≤ depth r b N := depth_le r hi
  obtain ⟨A₃,m₃,c₃,test⟩ := hJ (depth r b i) (by unfold depth; omega) L
  refine ⟨depth r b i,le,A₁ ∪ A₂ ∪ A₃,(m₁.union m₂).union m₃,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add c₁ c₂)) c₃).trans ?_)
    exact le_of_eq (by unfold η; ring)
  exact exclude r norm p h v pb small pM.le budget hn hl guard
    (precise_mono r (normalized norm V) prec pb le) st fit test

theorem cover {U : Plane K} (hp : p.Positive) (span : Probe.full V (Natural.code r norm))
    (v : invariant s V) (high : strictAbove r norm p V) (f : invariant s U) (sub : V ≤ U) :
    Probe.covered s c V U p :=
  Probe.jumps.cover r norm p hp span v f sub (jumps r norm p hp v high)

end Alignment
end CutOverlaps.Dictionary.MetricCode
end
