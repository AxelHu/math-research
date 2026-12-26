import CutOverlaps.AngleBudget
import CutOverlaps.ConformalDirection

/-! Dyadic annuli for errors, derivative sizes, and distances. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
variable {r s t a b : ℝ} {k j u v w l M i : ℕ}

def annulus (k w : ℕ) (r : ℝ) := period (k+w) ≤ r ∧ period w * r ≤ period k

theorem annulus.pos (h : annulus k w r) : 0 < r := (period_pos _).trans_le h.1

theorem shorter (h : i ≤ j) : period j ≤ period i := TestGeometry.mesh_mono h

theorem annulus.enlarge (h : annulus k w r) (e : w ≤ l) : annulus k l r :=
  ⟨(shorter (Nat.add_le_add_left e k)).trans h.1,
    (mul_le_mul_of_nonneg_right (shorter e) h.pos.le).trans h.2⟩

theorem annulus.mul (h : annulus k w r) (g : annulus j l s) : annulus (k+j) (w+l) (r*s) := by
  constructor
  · rw [show k+j+(w+l) = k+w+(j+l) by omega,Angles.period_add (k+w)]
    exact mul_le_mul h.1 g.1 (period_pos _).le h.pos.le
  rw [Angles.period_add,Angles.period_add,mul_mul_mul_comm]
  exact mul_le_mul h.2 g.2 (mul_pos (period_pos _) g.pos).le (period_pos _).le

theorem annulus.comparable (h : annulus k w r) (lower : r ≤ 2*s) (upper : s ≤ 2*r) :
    annulus k (w+1) s := by
  constructor
  · rw [←Nat.add_assoc]
    linarith only [h.1,lower,Phase.finer (k+w)]
  refine (mul_le_mul_of_nonneg_left upper (period_pos _).le).trans ?_
  rw [←mul_assoc,mul_comm (period _),←Phase.finer]
  exact h.2

theorem annulus.relative (h : annulus k w r) (hit : t ≤ period (k+w+M))
    (half : period M ≤ 1/2) (e : |s-r| ≤ t) :
    t ≤ period M * r ∧ annulus k (w+1) s := by
  have u := hit.trans (show period (k+w+M) ≤ period M * r by
    rw [Angles.period_add,mul_comm]; exact mul_le_mul_of_nonneg_left h.1 (period_pos _).le)
  have le := u.trans (mul_le_mul_of_nonneg_right half h.pos.le)
  have a := abs_le.mp e
  exact ⟨u,h.comparable (by linarith only [a.1,le]) (by linarith only [a.2,le,h.pos])⟩

theorem distance_range (h : annulus (i+k) (w+2) r)
    (lower : period (i+j+w) * s ≤ r) (upper : period w * r ≤ period (i+j) * s)
    (room : j+(2*w+2) ≤ k) (eq : u = k-(j+(2*w+2))) :
    period (u+(4*w+4)) ≤ s ∧ s ≤ period u := by
  constructor
  · apply le_of_mul_le_mul_left _ (period_pos (i+j))
    refine le_trans ?_ upper
    rw [←Angles.period_add,show i+j+(u+(4*w+4)) = w+(i+k+(w+2)) by omega,
      Angles.period_add w]
    exact mul_le_mul_of_nonneg_left h.1 (period_pos _).le
  apply le_of_mul_le_mul_left _ (period_pos (w+2+(i+j+w)))
  rw [Angles.period_add (w+2),mul_assoc,←mul_assoc,←Angles.period_add,
    ←Angles.period_add,show w+2+(i+j+w)+u = i+k by omega]
  rw [Angles.period_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left lower (period_pos _).le).trans h.2

end Bearing
end CutOverlaps.Lorentz
end

/-! A fixed number of dyadic levels accounts for the variation of derivatives. This bookkeeping is multiplicative under composition. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
variable {K I U : Set E} {k j i u w l M : ℕ} {F G H : Lift E}

def scales (K : Set E) (F : Lift E) (k w : ℕ) :=
  ∀ x ∈ K, annulus k w (F.scale (some x))

theorem scales.enlarge (s : scales K F k w) (h : w ≤ l) :
    scales K F k l := fun _ hx => (s _ hx).enlarge h

theorem scales.lower (s : scales K F k w) : scales K F 0 (k+w) := by
  intro x hx
  rw [annulus,zero_add]
  refine ⟨(s x hx).1,?_⟩
  have upper := (s x hx).2.trans (shorter (Nat.zero_le k))
  exact (mul_le_mul_of_nonneg_right (shorter (Nat.le_add_left w k))
    (F.scale_pos _).le).trans upper

theorem scales.mul (s : scales K F k w) (t : scales K G j l) (h : G.forward K) :
    scales K (F*G) (k+j) (w+l) := by
  intro x hx
  rw [Lift.scale_mul,G.eval_eq h hx]
  exact (s _ (G.eval_mem h hx)).mul (t _ hx)

theorem scales.distance (s : scales K F k w) (h : F.forward K) (hx : x ∈ K) (hy : y ∈ K) :
    period (k+w) * dist x y ≤ dist (F.value x) (F.value y) ∧
    period w * dist (F.value x) (F.value y) ≤ period k * dist x y := by
  have e := F.distance (F.finite (F.regular h hx)) (F.finite (F.regular h hy))
  have lp := period_pos (k+w)
  have p := period_pos w
  have q := period_pos k
  constructor
  · rw [←sq_le_sq₀ (by positivity) dist_nonneg,mul_pow,e,sq (period _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (s x hx).1 (s y hy).1 lp.le (F.scale_pos _).le) (sq_nonneg _)
  rw [←sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,e,←mul_assoc,
    sq (period w),sq (period k),mul_mul_mul_comm (period w)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (s x hx).2 (s y hy).2 (mul_pos p (F.scale_pos _)).le q.le) (sq_nonneg _)

end Bearing
end CutOverlaps.Lorentz
end

/-! A tolerance in the output yields a definite, detectable input annulus at every sufficiently fine depth. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
variable {K I U : Set E} {k j i u w l M : ℕ} {F G H : Lift E}

variable {L : ℝ} {c : Collar I U}

theorem Tight.measured (fit : Tight K c F G L (period M)) (hx : x ∈ K)
    (ann : annulus (i+k) w (Core.heightDiff K F G)) :
    annulus (i+k) (w+1) ‖delta F G x‖ ∧ 0 < ‖delta F G x‖ :=
  ⟨ann.comparable (fit.good x hx) (by linarith only [fit.bound.norm hx,fit.live]),
    fit.nonzero hx⟩

theorem Tight.locate (fit : Tight K c F G L (period M)) (hx : x ∈ K) (hy : y ∈ K)
    (h : H.forward K) (g : G.forward K)
    (ann : annulus (i+k) w (Core.heightDiff K F G))
    (sz : scales K (G*H) (i+j) w)
    (room : j+(2*w+2) ≤ k) (eq : u = k-(j+(2*w+2))) (short : M ≤ u)
    (hit : dist ((F*H).value x) ((G*H).value y) ≤ period (i+k+(w+1)+M)) :
    Witness K F G H x y (period M) ∧
    period (u+(4*w+4)) ≤ dist y x ∧ dist y x ≤ period u := by
  have hK := Pulse.value_in h hx
  have hU : H.value x ∈ U := c.sub (fit.sub hK)
  have id : delta F G (H.value x) = (F*H).value x - (G*H).value x := by
    rw [delta,←evaluated fit.first hU,←evaluated fit.second hU,
      Pulse.value_mul (H.regular h hx) (F.regular fit.first hU),
      Pulse.value_mul (H.regular h hx) (G.regular fit.second hU)]
  have e : |dist ((G*H).value y) ((G*H).value x) - ‖delta F G (H.value x)‖| ≤
      dist ((F*H).value x) ((G*H).value y) := by
    rw [id,←dist_eq_norm,abs_sub_comm]
    exact abs_dist_sub_le _ _ _
  obtain ⟨small,r⟩ := (fit.measured hK ann).1.relative hit fit.small e
  obtain ⟨lo,hi⟩ := sz.distance (G.forward_mul g h) hy hx
  have range := distance_range r lo hi room eq
  exact ⟨⟨hy,(period_pos _).trans_le range.1,range.2.trans (shorter short),small⟩,range⟩

end Bearing
end CutOverlaps.Lorentz
end

/-! All admissible derivative tags and their linear bounds can be chosen simultaneously. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

theorem allowance (c : ℝ) : ∃ B : ℕ, period B * c ≤ 1 := by
  have lim := Ball.periods_zero.mul_const c
  rw [zero_mul] at lim
  exact (lim.eventually (ge_mem_nhds zero_lt_one)).exists

variable {A : Type*} [Fintype A] [Nonempty A] [FiniteDimensional ℝ E] [Nontrivial E]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} (ho : o ∈ Ω)

def tag (f : A → Lift E) (o : E) {n : ℕ} (w : Word A n) := Core.level f o n (extend w)

structure Clock (f : A → Lift E) (o : E) where
  upper : ℕ
  margin : ℕ
  cap : ∀ n (w : Word A n), tag f o w ≤ n*upper
  rate : ∀ n (w : Word A n), scales (range (Core.point f o)) (Pulse.word f w) (tag f o w) margin

include q ho in
theorem clock : Nonempty (Clock f o) := by
  obtain ⟨A₀,cap⟩ := q.level_cap ho
  obtain ⟨b,low⟩ := allowance (2*q.c.distortion)
  obtain ⟨d,high⟩ := allowance (max 1 q.c.constant)
  refine ⟨⟨A₀,max b d,fun n w => cap n (extend w),?_⟩⟩
  intro n w z hz
  have eq : Pulse.word f w = multiply f n (extend w) := by
    rw [←product_path,read_extend,Pulse.word]
  have a := q.size_compare (range_nonempty (Core.point f o)) (q.compact_range ho)
    (q.range_inside ho) (q.range_forward ho) (List.ofFn w) (q.range_inside ho hz)
  have t := Lift.le_size (product f (List.ofFn w))
    (product_forward f (q.range_forward ho) _) (q.compact_range ho) hz
  rw [←show Pulse.word f w = product f (List.ofFn w) from rfl,eq] at a t
  rw [eq]
  have p := (multiply f n (extend w)).scale_pos (some z)
  constructor
  · have aux := (q.level_lower ho n (extend w)).trans
      (mul_le_mul_of_nonneg_left a zero_le_two)
    rw [tag,Angles.period_add,mul_comm]
    refine (mul_le_mul (shorter (le_max_left _ _)) aux (period_pos _).le (period_pos _).le).trans ?_
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_of_le_one_left p.le (by rwa [mul_assoc])
  have aux := t.trans (q.level_upper ho n (extend w))
  refine (mul_le_mul (shorter (le_max_right _ _)) aux p.le (period_pos _).le).trans ?_
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (period_pos _).le high

end Bearing
end CutOverlaps.Lorentz
end

/-! The target grid depends on the recorded derivative scale. Tests may be thickened to allow input perturbations within one fine child. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} (ho : o ∈ Ω)
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} (clk : Clock f o)

def depth (b w j : ℕ) := b - (j+(2*w+2))

def spread (M w : ℕ) := M+(4*w+4)+1

def accuracy (i b w M : ℕ) := period (i+b+(w+1)+M)

def targets {I : Type*} [Fintype I] (p : Process A) (d : Coding A I) (M b w j : ℕ)
    (t : ℝ) : Set (Path A) :=
  heavy p.law (d.cell 0 (depth b w j + spread M w)) (d.cell 0 (depth b w j)) t

def compatibleAt (T : Finset (Core.UnitVector E)) (F G : Lift E) (i b w : ℕ) (t : ℝ) (x : Path A) : Set J₀ :=
  {v | ∃ z ∈ targets p (q.readings ho N T) M b w (tag f o v) t,
    dist ((F * Pulse.word f v).value (Core.point f o x))
      ((G * Pulse.word f v).value (Core.point f o z)) ≤ accuracy i b w M}

theorem layer {l : ℕ} (fit : Tight K₀ q.c F G L (period M)) (d : 1 ≤ D)
    (size : 2*factor q.c L + 2 ≤ D) (fine : Core.resolves T) (outer : q.c.constant ≤ R)
    (source : G.forward K₀) (ann : annulus (i+b) w (Core.heightDiff K₀ F G))
    (sz : scales K₀ G i l) (enough : l+clk.margin ≤ w)
    (room : m.m*clk.upper+(2*w+2)+M ≤ b)
    (j : ℕ) (t : ℝ) (x : Path A) :
    (μ₀).real ((compatibleAt (N := N) ho m T F G i b w t x ∩
        {v | tag f o v = j}) \ marked m ⟨_,q.member ho x⟩) * tolerance t ≤
      boxes (Core.Short A N × ↥T) R * cost E ι D M α := by
  apply column (N := N) ho m fit d size fine outer (depth b w j) (4*w+4) t x
  rintro v ⟨⟨z,hz,hit⟩,same⟩
  change tag f o v = j at same
  subst j
  have act : (Pulse.word f v).forward K₀ := product_forward f (q.range_forward ho) _
  have bound := (sz.mul (clk.rate _ v) act).enlarge enough
  have le := clk.cap _ v
  exact ⟨z,hz,fit.locate (mem_range_self x) (mem_range_self z) act source ann bound
    (by omega) rfl (by unfold depth; omega) hit⟩

end Bearing
end CutOverlaps.Lorentz
end

/-! The tag count and a fixed list cost fit into the strict exponent gap. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles Grid

theorem choose_length {u v : ℝ} (ex : Exponents u v) (W : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ B C : ℕ, ∀ᶠ j : ℕ in atTop, ∀ r : ℕ, r ≤ C*(H*j) →
       ((r+1:ℕ):ℝ) * ((B:ℝ) * tolerance (ex.a * (H*j:ℕ))) ≤
       period j * tolerance (ex.d * spread (H*j) (W*j)) := by
  let X : ℝ := 1+ex.d*(4*W+5)
  obtain ⟨H,hH,pay⟩ := ex.list_payment X
  refine ⟨H,hH,fun B C => ?_⟩
  have lim : Tendsto (fun j : ℕ => H*j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j hH) tendsto_id
  filter_upwards [lim.eventually (pay ((C+1:ℝ)*B) 1),eventually_gt_atTop 0] with j paid hj
  intro r hr
  have bound : ((r+1:ℕ):ℝ) * B ≤ ((C+1:ℝ)*B)*(H*j:ℕ)^1 := by
    rw [pow_one,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have : r+1 ≤ (C+1)*(H*j) := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add hr (Nat.mul_pos hH hj)
    exact_mod_cast this
  have small : tolerance (ex.τ*(H*j:ℕ)) ≤ 1 :=
    (tolerance_anti (mul_nonneg ex.slope.le (Nat.cast_nonneg _))).trans_eq (by simp [tolerance])
  rw [←mul_assoc]
  refine (paid j le_rfl _ ((mul_le_of_le_one_right (by positivity) small).trans bound)).trans ?_
  rw [period,←tolerance_add,←tolerance_add]
  apply tolerance_anti
  unfold X spread
  push_cast
  have hd := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ j by exact_mod_cast hj) ex.dpos.le
  linarith only [hd]

end Bearing
end CutOverlaps.Lorentz
end

/-! Sum over the derivative scale without conditioning the angular observation on it. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} (ho : o ∈ Ω)
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} (clk : Clock f o)

theorem columns {l : ℕ} (fit : Tight K₀ q.c F G L (period M)) (d : 1 ≤ D)
    (size : 2*factor q.c L + 2 ≤ D) (fine : Core.resolves T) (outer : q.c.constant ≤ R)
    (source : G.forward K₀) (ann : annulus (i+b) w (Core.heightDiff K₀ F G))
    (sz : scales K₀ G i l) (enough : l+clk.margin ≤ w)
    (room : m.m*clk.upper+(2*w+2)+M ≤ b)
    (t : ℝ) (x : Path A) :
    (μ₀).real (compatibleAt (N := N) ho m T F G i b w t x \ marked m ⟨_,q.member ho x⟩) *
        tolerance t ≤
      ((m.m*clk.upper+1 : ℕ):ℝ) * (boxes (Core.Short A N × ↥T) R * cost E ι D M α) := by
  let a := compatibleAt (N := N) ho m T F G i b w t x
  let z := marked m ⟨_,q.member ho x⟩
  let W (j : ℕ) := (a ∩ {v | tag f o v = j}) \ z
  let U := Finset.range (m.m*clk.upper+1)
  have sub : a \ z ⊆ ⋃ j ∈ U, W j :=
    fun v hv => mem_iUnion₂.mpr ⟨tag f o v,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (clk.cap m.m v)),⟨hv.1,rfl⟩,hv.2⟩
  have upper := (measureReal_mono sub (measure_ne_top (μ₀) _)).trans
    (measureReal_biUnion_finset_le U W)
  apply (mul_le_mul_of_nonneg_right upper (tolerance_pos t).le).trans
  rw [Finset.sum_mul]
  have each (j : ℕ) (_ : j ∈ U) : (μ₀).real (W j) * tolerance t ≤
      boxes (Core.Short A N × ↥T) R * cost E ι D M α :=
    layer (N := N) ho m clk fit d size fine outer source ann sz enough room j t x
  refine (Finset.sum_le_sum each).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  simp only [U,Finset.card_range]

end Bearing
end CutOverlaps.Lorentz
end

/-! The derivative flag is measurable on the actual spelling and terminal path. Countably many simultaneous digit patterns suffice. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} (ho : o ∈ Ω)
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T

open scoped Motion

theorem countable_test {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] {g : X → Y} (meas : Measurable g)
    {S : Set X} (const : ∀ x y, g x = g y → y ∈ S → x ∈ S) : MeasurableSet S := by
  have eq : g ⁻¹' (g '' S) = S := by
    refine Subset.antisymm ?_ (subset_preimage_image g S)
    rintro x ⟨y,hy,same⟩
    exact const x y same.symm hy
  exact eq ▸ meas (Set.to_countable _).measurableSet

def alarm : Angles.Screen μ₀ (Path A) β where
  label := m.guard.label
  angle x := m.guard.angle ⟨_,q.member ho x⟩
  t := m.guard.t
  cap := m.guard.cap
  gap := m.guard.gap
  count _ := m.guard.count _
  information _ := m.guard.information _

omit [Nonempty A] [Nonempty ι] in
theorem alarm_meas : MeasurableSet (alarm ho m).mark := by
  let a (v : J₀) (j : Motion.Entries ι) (x : ↥q.I) :=
    Motion.data e ((Pulse.word f v).motion x.val) j
  have cont (v : J₀) (j : Motion.Entries ι) : Continuous (a v j) := by
    have lip : LipschitzWith ⟨q.c.speed,q.c.speed_pos.le⟩ (a v j) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq]
      exact (Motion.data_lip e _ _ j).trans
        ((q.c.motion_lipschitz (Pulse.word f v) (Pulse.insideU q v) y.property x.property).trans_eq
          (by rw [←dist_eq_norm]; rfl))
    exact lip.continuous
  let pat (x : Path A) (v : J₀) (j : Motion.Entries ι) :=
    digit M 0 (a v j ⟨_,q.member ho x⟩)
  have meas : Measurable pat := by
    refine measurable_pi_lambda _ fun v => measurable_pi_lambda _ fun j => ?_
    have h := (cont v j).measurable.comp (show Measurable (fun x => (⟨_,q.member ho x⟩ : ↥q.I)) from (q.point_measurable ho).subtype_mk)
    exact ((h.add_const 0).div_const (period M)).floor
  apply countable_test (g := fun r : J₀ × Path A => (r.1,pat r.2))
    (measurable_fst.prodMk (meas.comp measurable_snd))
  rintro ⟨v,x⟩ ⟨w,y⟩ eq
  obtain ⟨rfl,common⟩ := Prod.mk.inj eq
  have same : (alarm ho m).angle x = (alarm ho m).angle y := by
    apply Cells.ext
    intro u
    ext z
    simp only [alarm,m.angle,Motion.record_eq]
    change (∀ j, pat x z j = pat x u j) ↔ (∀ j, pat y z j = pat y u j)
    rw [common]
  simp only [Screen.mark,mem_setOf_eq,same,imp_self]

end Bearing
end CutOverlaps.Lorentz
end
