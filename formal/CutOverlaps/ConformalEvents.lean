import CutOverlaps.ConformalAnnuli

/-! Tests on the terminal point. An arbitrary union of open balls is a Borel event. -/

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
variable {b w i : ℕ} {t : ℝ}

theorem sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [MeasurableSingletonClass X] {S : Set (X × Y)}
    (meas : ∀ x, MeasurableSet (rows S x)) : MeasurableSet S := by
  have eq : S = ⋃ x, ({x} : Set X) ×ˢ rows S x := by
    ext z
    simp [rows]
  rw [eq]
  exact MeasurableSet.iUnion fun x => (measurableSet_singleton _).prod (meas x)

def balls (T : Finset (Core.UnitVector E)) (G : Lift E) (i b w : ℕ) (t : ℝ)
    (v : J₀) : Set E :=
  ⋃ z ∈ targets p (q.readings ho N T) M b w (tag f o v) t,
    Metric.ball ((G * Pulse.word f v).value (Core.point f o z)) (accuracy i b w M / 2)

omit [Nonempty ι] in
theorem balls_open (v : J₀) :
    IsOpen (balls (N := N) ho m T G i b w t v) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

def attempt (T : Finset (Core.UnitVector E)) (F G : Lift E) (i b w : ℕ)
    (t : ℝ) : Set (J₀ × Path A) :=
  {z | (F * Pulse.word f z.1).value (Core.point f o z.2) ∈ balls (N := N) ho m T G i b w t z.1}

omit [Nonempty ι] in
theorem attempt_meas (a : F.forward q.U) :
    MeasurableSet (attempt (N := N) ho m T F G i b w t) := by
  apply sections
  intro v
  let X := F * Pulse.word f v
  have u := F.forward_mul a (Pulse.insideU q v)
  have c : ContinuousOn (evaluate X.act) q.I :=
    fun _ h => (X.eval_cont u (q.c.sub h)).continuousWithinAt
  have r : Measurable (fun x => (⟨_,q.member ho x⟩ : ↥q.I)) :=
    (q.point_measurable ho).subtype_mk
  have meas := (continuousOn_iff_continuous_restrict.mp c).measurable.comp r
  have eq : (fun x => X.value (Core.point f o x)) =
      (q.I.restrict (evaluate X.act)) ∘ (fun x => (⟨_,q.member ho x⟩ : ↥q.I)) :=
    funext fun x => evaluated u (q.c.sub (q.member ho x))
  change MeasurableSet ((fun x => X.value (Core.point f o x)) ⁻¹' balls (N := N) ho m T G i b w t v)
  rw [eq]
  exact meas (balls_open ho m v).measurableSet

end Bearing
end CutOverlaps.Lorentz
end

/-! Two elementary conditioning estimates for the initial letters. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

open Angles
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {π : Measure X} [IsProbabilityMeasure π] {ν : Measure Y} [IsProbabilityMeasure ν]
  {U : Set (X × Y)} {B : Set X} {a : ℝ}

theorem row_bound (h : MeasurableSet U) (m : MeasurableSet B)
    (low : ∀ x ∈ B, a ≤ ν.real (rows U x)) :
    a * π.real B ≤ (π.prod ν).real U := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [Measure.prod_apply h,ENNReal.ofReal_mul' measureReal_nonneg,
    Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [←setLIntegral_const,←lintegral_indicator m]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).mpr (low x hx)
  rw [indicator_of_notMem hx]
  exact zero_le _

theorem row_price (h : MeasurableSet U) (m : MeasurableSet B) (pos : 0 ≤ a)
    (high : ∀ x ∉ B, ν.real (rows U x) ≤ a) :
    (π.prod ν).real U ≤ π.real B + a := by
  have low : ∀ x ∈ Bᶜ, 1-a ≤ ν.real (rows Uᶜ x) := by
    intro x hx
    have mr : MeasurableSet (rows U x) := h.preimage (measurable_const.prodMk measurable_id)
    change 1-a ≤ ν.real (rows U x)ᶜ
    rw [probReal_compl_eq_one_sub mr]
    exact sub_le_sub_left (high x hx) 1
  have r := row_bound (π := π) h.compl m.compl low
  rw [probReal_compl_eq_one_sub m,probReal_compl_eq_one_sub h] at r
  linarith only [r,mul_nonneg pos (measureReal_nonneg (μ := π) (s := B))]

end Bearing
end CutOverlaps.Lorentz
end

/-! A nearby representative is accepted on the heavy children, except for the shared flag. -/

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
variable {b w i : ℕ} {t : ℝ}

include ho in
omit [Nonempty A] [Nonempty ι] [MeasurableSpace E] [BorelSpace E] in
theorem shift_bound {r : ℝ} (a : F.forward q.U) (g : G.forward q.U)
    (bd : bounded K₀ F G r) (v : J₀) (z : Path A) :
    dist ((F * Pulse.word f v).value (Core.point f o z))
      ((G * Pulse.word f v).value (Core.point f o z)) ≤ r := by
  have act : (Pulse.word f v).forward K₀ := product_forward _ (q.range_forward ho) _
  rw [dist_eq_norm,←compare_at (Pulse.insideU q v) g a (q.c.sub (q.member ho z))]
  exact bd.norm (Pulse.value_in act (mem_range_self _))

omit [Nonempty ι] in
theorem success (a : F.forward q.U) (g : G.forward q.U)
    (bd : bounded K₀ F G (accuracy i b w M / 4))
    (hit : 0 ≤ β) (pos : 0 < t) (profile : Profile p d₀ (spread M w) t β) :
    β ≤ ((μ₀).prod p.law).real
      (attempt (N := N) ho m T F G i b w t \ (alarm ho m).mark) := by
  apply (alarm ho m).true_mass hit (alarm_meas ho m) (attempt_meas ho m a)
  intro v
  let u := depth b w (tag f o v)
  refine ⟨(d₀).cell 0 (u+spread M w),(d₀).cell 0 u,t,pos,
    (grid_cost p d₀ u (spread M w)).trans_le (profile u),?_⟩
  intro z hz
  change _ ∈ balls (N := N) ho m T G i b w t v
  refine mem_iUnion₂.mpr ⟨z,hz,Metric.mem_ball.mpr ((shift_bound ho m a g bd v z).trans_lt ?_)⟩
  have : 0 < accuracy i b w M := period_pos _
  linarith

end Bearing
end CutOverlaps.Lorentz
end

/-! Column bound for every perturbation within a quarter of the detection radius. -/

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
variable {b w i : ℕ} {t : ℝ}

variable (clk : Clock f o)

theorem failure {l j : ℕ} (fit : Tight K₀ q.c F G L (period M)) (d : 1 ≤ D)
    (size : 2*factor q.c L + 2 ≤ D) (fine : Core.resolves T) (outer : q.c.constant ≤ R)
    (source : G.forward K₀) (ann : annulus (i+b) w (Core.heightDiff K₀ F G))
    (sz : scales K₀ G i l) (enough : l+clk.margin ≤ w)
    (room : m.m*clk.upper+(2*w+2)+M ≤ b)
    (pay : ((m.m*clk.upper+1 : ℕ):ℝ) * (boxes (Core.Short A N × ↥T) R * cost E ι D M α) ≤
      period j * tolerance t)
    {Y : Lift E} (a : Y.forward q.U) (bd : bounded K₀ Y F (accuracy i b w M / 4)) :
    ((μ₀).prod p.law).real
      (attempt (N := N) ho m T Y G i b w t \ (alarm ho m).mark) ≤ period j := by
  apply col_upper ((attempt_meas ho m a).diff (alarm_meas ho m)) (period_pos _).le
  intro x
  refine le_trans ?_ ((le_of_mul_le_mul_right
    ((columns (N := N) ho m clk fit d size fine outer source ann sz enough room t x).trans pay)
    (tolerance_pos t)))
  refine measureReal_mono ?_
  rintro v ⟨h,notMarked⟩
  change _ ∈ balls (N := N) ho m T G i b w t v at h
  obtain ⟨z,hz,small⟩ := mem_iUnion₂.mp h
  refine ⟨⟨z,hz,?_⟩,notMarked⟩
  have near := shift_bound ho m a fit.first bd v x
  apply (dist_triangle _ ((Y * Pulse.word f v).value (Core.point f o x)) _).trans
  rw [dist_comm _ ((Y * Pulse.word f v).value _)]
  have live : 0 < accuracy i b w M := period_pos _
  linarith only [near,Metric.mem_ball.mp small,live]

end Bearing
end CutOverlaps.Lorentz
end

/-! Data shared by all proposed prefixes and by every tested resolution at one sample size. -/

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
variable {b w i : ℕ} {t : ℝ}

structure Stage (ho : o ∈ Ω) (e : OrthonormalBasis ι ℝ E) (p : Process A) (N : ℕ)
    (T : Finset (Core.UnitVector E)) (s : Core.Samples q o) (clk : Clock f o) (k j l z : ℕ)
    (β : ℝ) where
  h : ℕ
  accepts : Set (Word A h)
  screen : Core.screened s p h accepts (period j)
  α : ℝ
  C : ℕ
  M : ℕ
  m : Pulse.Marker q e p α β k C M
  w : ℕ
  t : ℝ
  pos : 0 < t
  hit : 0 < β
  profile : Profile p (q.readings ho N T) (spread M w) t β
  small : period M ≤ 1/2
  tame : 2*s.L*period M ≤ 1/2
  localSize : q.c.stiff*period M ≤ 1
  c : ℕ
  loss : period c * s.C ≤ 1
  enlarge : l+c*h ≤ w
  wide : l + (h*clk.upper + clk.margin) + clk.margin ≤ w
  room : m.m*clk.upper + (2*w+2) + M ≤ z
  depth : w+M+6 ≤ z
  length : h+m.m ≤ z
  D : ℕ
  R : ℕ
  d : 1 ≤ D
  size : 2*factor q.c s.L + 2 ≤ D
  fine : Core.resolves T
  outer : q.c.constant ≤ R
  pay : ((m.m*clk.upper+1 : ℕ):ℝ) * (boxes (Core.Short A N × ↥T) R * cost E ι D M α) ≤
    period j * tolerance t

end Bearing
end CutOverlaps.Lorentz
end

/-! All precision margins and prefix lengths are linear in a common parameter. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

theorem tiny (u v : ℝ) :
    ∀ᶠ M : ℕ in atTop, period M ≤ 1/2 ∧ u * period M ≤ 1/2 ∧ v * period M ≤ 1 := by
  have h := Ball.periods_zero
  have a := h.const_mul u
  have b := h.const_mul v
  rw [mul_zero] at a b
  exact (h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    ((a.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    (b.eventually (ge_mem_nhds zero_lt_one)))

theorem widths (a B c u v : ℕ) :
    ∃ W : ℕ, ∀ j : ℕ, 0 < j →
      a*j+c*(B*j) ≤ W*j ∧ a*j+(B*j*u+v)+v ≤ W*j := by
  refine ⟨a+c*B+B*u+v+v,fun j pos => ?_⟩
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm j u]
  have le := Nat.le_mul_of_pos_right v pos
  omega

theorem margins (B C H W u : ℕ) :
    ∃ Z : ℕ, ∀ j m : ℕ, 0 < j → m ≤ C*(H*j) →
      m*u+(2*(W*j)+2)+H*j ≤ Z*j ∧ W*j+H*j+6 ≤ Z*j ∧ B*j+m ≤ Z*j := by
  refine ⟨C*H*u+2*W+H+B+C*H+W+6,fun j m pos le => ?_⟩
  have top := Nat.mul_le_mul_right u le
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm j u] at top ⊢
  omega

end Bearing
end CutOverlaps.Lorentz
end

/-! Localization and separation survive passage to a random prefix at a linear precision cost. -/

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
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

omit [Nonempty ι] [Nonempty A] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [FiniteDimensional ℝ E] in
theorem restrict_bound {K U : Set E} {H : Lift E} (sub : K ⊆ U)
    (a : F.forward U) (g : G.forward U)
    (bd : bounded K F G t) (h : H.forward K) (u : H.forward U) :
    bounded K (F*H) (G*H) t := by
  intro x hx
  have y := sub hx
  rw [←evaluated (F.forward_mul a u) y,←evaluated (G.forward_mul g u) y,dist_eq_norm,
    ←compare_at u g a y]
  exact bd.norm (Pulse.value_in h hx)

omit [Nonempty ι] in
theorem Stage.transported (a : F.forward q.U) (g : G.forward q.U)
    (ann : annulus b l (Core.heightDiff K₀ F G)) (v : W₀) :
    annulus b r.w (Core.heightDiff K₀ (F*Pulse.word f v) (G*Pulse.word f v)) := by
  let H := Pulse.word f v
  have u := Pulse.insideU q v
  have h : H.forward K₀ := product_forward _ (q.range_forward ho) _
  have nn := Core.height_nonneg ho (F.forward_mul a u) (G.forward_mul g u)
  obtain ⟨z,peak,_⟩ := Core.peaks ho (F.forward_mul a u) (G.forward_mul g u)
  obtain ⟨_,_,bd⟩ := Core.peaks ho a g
  have hi := (restrict_bound ((q.range_inside ho).trans q.c.sub) a g bd h u).norm
    (mem_range_self z)
  rw [←peak] at hi
  have dec : Core.heightDiff K₀ F G ≤ s.C^r.h * Core.heightDiff K₀ (F*H) (G*H) := by
    simpa only [List.length_ofFn] using s.decrease ho a g (List.ofFn v)
  have price : period (r.c*r.h) * s.C^r.h ≤ 1 := by
    rw [period,tolerance_nat,pow_mul,←tolerance_nat,←mul_pow]
    exact pow_le_one₀ (mul_nonneg (period_pos _).le (zero_le_one.trans s.one)) r.loss
  constructor
  · apply (shorter (Nat.add_le_add_left r.enlarge b)).trans
    rw [←Nat.add_assoc,Angles.period_add (b+l),mul_comm]
    apply (mul_le_mul_of_nonneg_left (ann.1.trans dec) (period_pos _).le).trans
    rw [←mul_assoc]
    exact mul_le_of_le_one_left nn price
  exact (mul_le_mul (shorter (by have := r.enlarge; omega : l ≤ r.w)) hi nn
    (period_pos _).le).trans ann.2

end Bearing
end CutOverlaps.Lorentz
end

/-! A single sample length works simultaneously at every sufficiently fine depth. -/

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
variable {t : ℝ}

omit [Nonempty ι] in
theorem stages (s : Core.Samples q o) (hp : p.Positive)
    (fine : Core.resolves T) {u : ℝ} (profile : UniformProfile p d₀ u)
    (ex : Exponents u (Fintype.card ι))
    (mark : ∀ᶠ M : ℕ in atTop, Nonempty (Pulse.Marker q e p ((Fintype.card ι:ℝ)-ex.a) ex.β k C M))
    (a : ℕ) :
    ∃ Z : ℕ, ∀ᶠ j : ℕ in atTop, Nonempty (Stage ho e p N T s clk k j (a*j) (Z*j) ex.β) := by
  obtain ⟨c,loss⟩ := allowance s.C
  obtain ⟨B,screen⟩ := s.prefix ho p hp
  obtain ⟨W,width⟩ := widths a B c clk.upper clk.margin
  obtain ⟨H,hH,payment⟩ := choose_length ex W
  obtain ⟨Z,suff⟩ := margins B C H W clk.upper
  obtain ⟨D,hD⟩ := exists_nat_gt (max 1 (2*factor q.c s.L+2))
  have d : 1 ≤ D := by exact_mod_cast ((le_max_left _ _).trans hD.le)
  obtain ⟨R,outer⟩ := exists_nat_gt q.c.constant
  let Q := boxes (Core.Short A N × ↥T) R * Motion.quota E ι D
  have lim : Tendsto (fun j : ℕ => H*j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j hH) tendsto_id
  have lim' : Tendsto (fun j : ℕ => spread (H*j) (W*j)) atTop atTop :=
    tendsto_atTop_mono (fun j => show H*j ≤ spread (H*j) (W*j) by unfold spread; omega) lim
  refine ⟨Z,?_⟩
  filter_upwards [eventually_gt_atTop 0,lim.eventually mark,lim'.eventually (profile.eventual ex),
    lim.eventually (tiny (2*s.L) q.c.stiff),payment Q (C*clk.upper)] with j pos mk sparse sizes pay
  obtain ⟨m⟩ := mk
  obtain ⟨accepts,hs⟩ := screen j pos
  obtain ⟨small,tame,localSize⟩ := sizes
  obtain ⟨room,deep,len⟩ := suff j m.m pos m.length
  refine ⟨⟨B*j,accepts,hs,_,C,H*j,m,W*j,_,mul_pos ex.dpos
      (Nat.cast_pos.mpr (show 0 < spread (H*j) (W*j) by unfold spread; omega)),
    ex.hit,sparse,small,tame,localSize,c,loss,(width j pos).1,(width j pos).2,
    room,deep,len,D,R,d,(le_max_right _ _).trans hD.le,fine,outer.le,?_⟩⟩
  have per := pay (m.m*clk.upper) (by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right clk.upper m.length)
  simpa only [cost,sub_sub_cancel,Q,Nat.cast_mul,mul_assoc] using per

end Bearing
end CutOverlaps.Lorentz
end

/-! The same rejection bit is used for every proposal, every reference prefix and every level. -/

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
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

def Stage.ballot (F G : Lift E) (i b : ℕ) : Set (W₀ × V₀ × Path A) :=
  {x | x.1 ∈ r.accepts ∧ x.2 ∈
    attempt (N := N) ho r.m T (F * Pulse.word f x.1) (G * Pulse.word f x.1) i b r.w r.t \
      (alarm ho r.m).mark}

omit [Nonempty ι] in
theorem Stage.ballot_meas (a : F.forward q.U) :
    MeasurableSet (r.ballot F G i b) := by
  apply sections
  intro v
  have h := (attempt_meas (N := N) (T := T) (G := G * Pulse.word f v) (i := i)
    (b := b) (w := r.w) (t := r.t) ho r.m (F.forward_mul a (Pulse.insideU q v))).diff
    (alarm_meas ho r.m)
  by_cases hx : v ∈ r.accepts
  · simpa only [rows,Stage.ballot,mem_setOf_eq,hx,true_and,setOf_mem_eq] using h
  simp [rows,Stage.ballot,hx]

omit [Nonempty ι] in
theorem Stage.fits (a : F.forward q.U) (g : G.forward q.U)
    (ann : annulus (i+b) l (Core.heightDiff K₀ F G)) (v : W₀)
    (good : Core.uniformOn K₀ (F * Pulse.word f v) (G * Pulse.word f v)) :
    Tight K₀ q.c (F * Pulse.word f v) (G * Pulse.word f v) s.L (period r.M) := by
  have x := F.forward_mul a (Pulse.insideU q v)
  have y := G.forward_mul g (Pulse.insideU q v)
  obtain ⟨_,_,bd⟩ := Core.peaks ho x y
  exact ⟨q.range_inside ho,x,y,s.large,s.lip,bd,(r.transported a g ann v).pos,good,
    period_pos _,r.small,r.tame,r.localSize⟩

end Bearing
end CutOverlaps.Lorentz
end

/-! Exponential separation for a single, fixed product experiment. -/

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
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

omit [Nonempty ι] in
theorem Stage.correct (a : F.forward q.U) (g : G.forward q.U)
    (bd : bounded K₀ F G (accuracy i b r.w r.M / 4)) :
    β/2 ≤ (P₀).real (r.ballot F G i b) := by
  letI : IsProbabilityMeasure π₀ := Measure.isProbabilityMeasure_map
    (measurable_block _ _).aemeasurable
  have meas := (toFinite r.accepts).measurableSet
  have half : 1/2 ≤ (π₀).real r.accepts := by
    have h := r.screen.2.1
    rw [probReal_compl_eq_one_sub meas] at h
    linarith
  refine le_trans (show β/2 ≤ β*(π₀).real r.accepts by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left half r.hit.le)
    (row_bound (r.ballot_meas a) meas ?_)
  intro v hv
  have u := Pulse.insideU q v
  have h : (Pulse.word f v).forward K₀ := product_forward _ (q.range_forward ho) _
  have d := restrict_bound ((q.range_inside ho).trans q.c.sub) a g bd h u
  refine (success ho r.m (F.forward_mul a u) (G.forward_mul g u) d r.hit.le r.pos r.profile).trans ?_
  exact measureReal_mono (fun _ hx => ⟨hv,hx⟩)

theorem Stage.wrongRow {Y : Lift E} (ya : Y.forward q.U) (a : F.forward q.U)
    (g : G.forward q.U) (gK : G.forward K₀) (long : z ≤ b)
    (bd : bounded K₀ Y F (accuracy i b r.w r.M / 4))
    (ann : annulus (i+b) l (Core.heightDiff K₀ F G)) (sz : scales K₀ G i l)
    (v : W₀) (good : Core.uniformOn K₀ (F * Pulse.word f v) (G * Pulse.word f v)) :
    ((ν₀).prod p.law).real (attempt (N := N) ho r.m T
      (Y*Pulse.word f v) (G*Pulse.word f v) i b r.w r.t \ (alarm ho r.m).mark) ≤ period j := by
  have u := Pulse.insideU q v
  have h : (Pulse.word f v).forward K₀ := product_forward _ (q.range_forward ho) _
  have d := restrict_bound ((q.range_inside ho).trans q.c.sub) ya a bd h u
  have qv := ((clk.rate _ v).lower).enlarge (Nat.add_le_add_right (clk.cap _ v) clk.margin)
  have sz' : scales K₀ (G * Pulse.word f v) i (l + (r.h*clk.upper + clk.margin)) := by
    simpa only [Nat.add_zero] using sz.mul qv h
  exact failure (N := N) (D := r.D) (T := T) (R := r.R) (L := s.L)
    (F := F * Pulse.word f v) (G := G * Pulse.word f v) (Y := Y * Pulse.word f v)
    (j := j) (l := l + (r.h*clk.upper + clk.margin)) (t := r.t) (w := r.w) (i := i) (b := b) ho r.m clk (r.fits a g ann v good) r.d r.size r.fine r.outer
    (G.forward_mul gK h) (r.transported a g ann v) sz' r.wide
    (r.room.trans long) r.pay (Y.forward_mul ya u) d

theorem Stage.incorrect {Y : Lift E} (ya : Y.forward q.U) (a : F.forward q.U)
    (g : G.forward q.U) (gK : G.forward K₀) (long : z ≤ b)
    (bd : bounded K₀ Y F (accuracy i b r.w r.M / 4))
    (ann : annulus (i+b) l (Core.heightDiff K₀ F G)) (sz : scales K₀ G i l) :
    (P₀).real (r.ballot Y G i b) ≤ 2*period j := by
  letI : IsProbabilityMeasure π₀ := Measure.isProbabilityMeasure_map
    (measurable_block _ _).aemeasurable
  let bad := {v : W₀ | v ∈ r.accepts ∧
    ¬ Core.uniformOn K₀ (F * Pulse.word f v) (G * Pulse.word f v)}
  have few : (π₀).real bad ≤ period j := r.screen.2.2 F G a g
  rw [two_mul]
  refine (row_price (r.ballot_meas ya) (toFinite bad).measurableSet (period_pos j).le
    ?_).trans (add_le_add few le_rfl)
  intro v hv
  by_cases accept : v ∈ r.accepts
  · have good := of_not_not fun hn => hv ⟨accept,hn⟩
    refine le_trans ?_ (r.wrongRow ya a g gK long bd ann sz v good)
    exact measureReal_mono fun _ hx => hx.2
  simp [rows,Stage.ballot,accept,(period_pos j).le]

end Bearing
end CutOverlaps.Lorentz
end
