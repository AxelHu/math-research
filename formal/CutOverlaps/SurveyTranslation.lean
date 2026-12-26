import CutOverlaps.ConformalDensity
import CutOverlaps.ConformalTesting

/-! Left translation after an arbitrary nonempty prefix stays in the collar. Its displacement is constant. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

theorem lands (q : Core Ω f) (w : List A) (hn : w ≠ []) :
    (product f w).lands q.U q.I := by
  cases w with
  | nil => exact False.elim (hn rfl)
  | cons a w =>
    intro x hx
    obtain ⟨y,hy,eq⟩ := product_forward f q.inside_U w x hx
    obtain ⟨z,hz,e⟩ := q.inner a y hy
    refine ⟨z,hz,?_⟩
    change (f a * product f w).act (some x) = _
    rw [Lift.act_mul,eq,e]

theorem forward (h : G.lands q.U q.I) (hv : ‖v‖ < q.c.δ) :
    (translation v * G).forward q.U := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := h x hx
  refine ⟨y+v,?_,by rw [Lift.act_mul,eq,translation_some]⟩
  by_contra out
  have d := q.c.far y hy _ out
  rw [dist_eq_norm,add_sub_cancel_left] at d
  exact hv.not_ge d

theorem translated (h : G.forward K) (hx : x ∈ K) (v : E) :
    (translation v * G).value x = G.value x + v := by
  apply Lift.value_eq
  rw [Lift.act_mul,G.eval_eq h hx,translation_some,evaluated h hx]

theorem constant (h : G.forward K) (a : (translation v * G).forward K) (hx : x ∈ K) :
    delta (translation v * G) G x = v := by
  rw [delta,←evaluated a hx,←evaluated h hx,translated h hx,add_sub_cancel_left]

variable [FiniteDimensional ℝ E] [Finite A] [Nonempty A] (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

include ho in
theorem height (h : G.forward q.U) (a : (translation v * G).forward q.U) :
    Core.heightDiff K₀ (translation v * G) G = ‖v‖ := by
  obtain ⟨z,e,_⟩ := Core.peaks ho a h
  rw [e,constant h a (q.c.sub (q.member ho z))]
end Scope
end CutOverlaps.Lorentz
end

/-! For one whole range of small translations, heavy cells of the original law are rarely hit by the translated law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} {e : OrthonormalBasis ι ℝ E} {β : ℝ}
    {N z : ℕ} {T : Finset (Core.UnitVector E)} {s : Core.Samples q o} {clk : Clock f o}
    (ho : o ∈ Ω) (r : Bearing.Stage ho e p N T s clk k j l z β)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A r.m.m
local notation "μ₀" => r.m.ν.map (block 0 r.m.m)

omit [Nonempty ι] in
theorem tight (g : G.forward q.U) (a : (translation v * G).forward q.U)
    (pv : 0 < ‖v‖) : Tight K₀ q.c (translation v * G) G s.L (period r.M) := by
  obtain ⟨_,_,bd⟩ := Core.peaks ho a g
  have e := height ho g a
  refine ⟨q.range_inside ho,a,g,s.large,s.lip,bd,e.symm ▸ pv,?_,
    period_pos _,r.small,r.tame,r.localSize⟩
  intro x hx
  rw [e,constant g a (q.c.sub (q.range_inside ho hx))]
  linarith only [pv]

theorem rare (g : G.forward q.U) (a : (translation v * G).forward q.U)
    (act : G.forward K₀) (ann : annulus (i+b) r.w ‖v‖)
    (sz : scales K₀ G i clk.margin) (hb : z ≤ b) :
    ((μ₀).prod p.law).real
      (attempt (N:=N) ho r.m T (translation v * G) G i b r.w r.t) ≤ period j + β := by
  have shape := tight ho r g a ann.pos
  have bound := r.wide
  have room := r.room
  have flat : bounded K₀ (translation v * G) (translation v * G)
      (accuracy i b r.w r.M / 4) := by
    intro y _
    rw [dist_self]
    exact div_nonneg (period_pos _).le (by norm_num)
  rw [←height ho g a] at ann
  have fail := failure ho r.m clk shape r.d r.size r.fine r.outer act ann sz
    (by omega) (by omega) r.pay a flat
  let B := (alarm ho r.m).mark
  let E₀ := attempt (N:=N) ho r.m T (translation v * G) G i b r.w r.t
  have sub : E₀ ⊆ E₀ \ B ∪ B := by
    intro y hy
    by_cases h : y ∈ B
    · exact .inr h
    exact .inl ⟨hy,h⟩
  apply (measureReal_mono sub).trans
  exact (measureReal_union_le _ _).trans
    (add_le_add fail ((alarm ho r.m).rare r.hit.le (alarm_meas ho r.m)))
end Scope
end CutOverlaps.Lorentz
end

/-! One marker word separates the two probability laws at the tested resolution. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} {e : OrthonormalBasis ι ℝ E} {β : ℝ}
    {N z : ℕ} {T : Finset (Core.UnitVector E)} {s : Core.Samples q o} {clk : Clock f o}
    (ho : o ∈ Ω) (r : Bearing.Stage ho e p N T s clk k j l z β)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A r.m.m
local notation "μ₀" => r.m.ν.map (block 0 r.m.m)

def spot (p : Process A) (f : A → Lift E) (o : E) (G : Lift E) (v : E) (c β : ℝ) :=
  ∃ S : Set (Path A), MeasurableSet S ∧ 2*β ≤ p.law.real S ∧
    p.law.real {y | ∃ x ∈ S, dist (G.value (Core.point f o y) + v)
      (G.value (Core.point f o x)) < c * ‖v‖} ≤ 3*β/2

def gain (w M : ℕ) := period (w+1+M) / 2

theorem row (g : G.forward q.U) (a : (translation v * G).forward q.U)
    (act : G.forward K₀) (ann : annulus (i+b) r.w ‖v‖)
    (up : ‖v‖ ≤ period (i+b)) (sz : scales K₀ G i clk.margin) (hb : z ≤ b)
    (hj : period j < β/2) :
    ∃ w : J₀, spot p f o (G * Pulse.word f w) v (gain r.w r.M) β := by
  let E₀ := attempt (N:=N) ho r.m T (translation v * G) G i b r.w r.t
  have sel : ∃ w : J₀, p.law.real (rows E₀ w) ≤ 3*β/2 := by
    by_contra! no
    have big : 3*β/2 ≤ ((μ₀).prod p.law).real E₀ :=
      row_lower (attempt_meas ho r.m a) (fun w => (no w).le)
    exact (show period j + β < 3*β/2 by linarith only [hj]).not_ge
      (big.trans (rare ho r g a act ann sz hb))
  obtain ⟨w,hw⟩ := sel
  let d := q.readings ho N T
  let u := depth b r.w (tag f o w)
  refine ⟨w,targets p d r.M b r.w (tag f o w) r.t,heavy_measurable _ _ _ _,
    many_heavy r.pos ((grid_cost p d u (spread r.M r.w)).trans_le (r.profile u)),?_⟩
  refine le_trans (measureReal_mono ?_) hw
  rintro y ⟨x,hx,dist⟩
  have le : gain r.w r.M * ‖v‖ ≤ accuracy i b r.w r.M / 2 := by
    unfold gain accuracy
    rw [Nat.add_assoc (i+b),Angles.period_add (i+b),div_mul_eq_mul_div,mul_comm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right up (period_pos _).le) (by norm_num)
  change ((translation v * G) * Pulse.word f w).value (Core.point f o y) ∈
    balls (N:=N) ho r.m T G i b r.w r.t w
  rw [mul_assoc,translated (G.forward_mul g (Pulse.insideU q w)) (q.c.sub (q.member ho y))]
  exact mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball.mpr (dist.trans_le le)⟩
end Scope
end CutOverlaps.Lorentz
end

/-! The relative size of the detecting ball is independent of the prescribed prefix. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} {e : OrthonormalBasis ι ℝ E} {β : ℝ}
    {N z : ℕ} {T : Finset (Core.UnitVector E)} {s : Core.Samples q o} {clk : Clock f o}
    (ho : o ∈ Ω) (r : Bearing.Stage ho e p N T s clk k j l z β)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A r.m.m
local notation "μ₀" => r.m.ν.map (block 0 r.m.m)

theorem mesh {t : ℝ} (pos : 0 < t) (small : t ≤ period (i+z)) :
    ∃ b ≥ z, period (i+b+1) ≤ t ∧ t ≤ period (i+b) := by
  have ex : ∃ m : ℕ, period (i+(z+m)+1) ≤ t := by
    obtain ⟨a,ha⟩ := (Ball.periods_zero.eventually (ge_mem_nhds pos)).exists
    exact ⟨a,(shorter (by omega : a ≤ i+(z+a)+1)).trans ha⟩
  refine ⟨z+Nat.find ex,Nat.le_add_right _ _,Nat.find_spec ex,?_⟩
  cases eq : Nat.find ex with
  | zero => simpa using small
  | succ m =>
    have lt := Nat.find_min ex (show m < Nat.find ex by omega)
    rw [Nat.add_succ,Nat.add_succ]
    exact (lt_of_not_ge lt).le

theorem oneScale (hj : period j < β/2) (hl : 1 ≤ l) (u : Word A n) (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : E, 0 < ‖v‖ → ‖v‖ < ε →
      ∃ w : J₀, spot p f o (Pulse.word f u * Pulse.word f w) v (gain r.w r.M) β := by
  let i := tag f o u
  refine ⟨min q.c.δ (period (i+z)),lt_min q.c.margin (period_pos _),?_⟩
  intro v pv hv
  obtain ⟨b,hb,dn,up⟩ := mesh pv (lt_min_iff.mp hv).2.le
  have a := forward (v:=v) (lands q (List.ofFn u) (by simpa using hn.ne')) (lt_min_iff.mp hv).1
  apply row ho r (Pulse.insideU q u) a (product_forward f (q.range_forward ho) _)
    _ up (clk.rate n u) hb hj
  have width := r.wide
  refine ⟨(shorter (Nat.add_le_add_left (show 1 ≤ r.w by omega) _)).trans dn,?_⟩
  exact (mul_le_of_le_one_left pv.le (show period r.w ≤ 1 by
    simpa [period,tolerance] using shorter (Nat.zero_le r.w))).trans up
end Scope
end CutOverlaps.Lorentz
end

/-! A fixed length and a fixed separation constant detect every sufficiently small nonzero translation after every nonempty prefix. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} {e : OrthonormalBasis ι ℝ E} {β : ℝ}
    {N z : ℕ} {T : Finset (Core.UnitVector E)} {s : Core.Samples q o} {clk : Clock f o}
    (ho : o ∈ Ω) (r : Bearing.Stage ho e p N T s clk k j l z β)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A r.m.m
local notation "μ₀" => r.m.ν.map (block 0 r.m.m)

def Detects (f : A → Lift E) (o : E) (p : Process A) (m : ℕ) (c β : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ u : Word A n, ∃ ε : ℝ, 0 < ε ∧ ∀ v : E, 0 < ‖v‖ → ‖v‖ < ε →
    ∃ w : Word A m, spot p f o (Pulse.word f u * Pulse.word f w) v c β

open Module

theorem separation [Nontrivial E] (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x)
    (lt : q.localDimension ho p < (finrank ℝ E : ℝ)) :
    ∃ m : ℕ, ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ Detects f o p m c β := by
  let e := stdOrthonormalBasis ℝ E
  haveI : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0,Module.finrank_pos⟩⟩
  obtain ⟨ex⟩ := Angles.choose_exponents (q.local_formula ho p).2
    (show q.localDimension ho p < (Fintype.card (Fin (finrank ℝ E)) : ℝ) by simpa using lt)
  obtain ⟨k,C,mark⟩ := q.marker ho span moves e p hp (sub_pos.mpr ex.below) ex.hit
  obtain ⟨N,late⟩ := q.late
  obtain ⟨T,fine⟩ := Core.directions E
  obtain ⟨s⟩ := q.sampling ho
  obtain ⟨clk⟩ := clock (q := q) ho
  obtain ⟨Z,stage⟩ := stages ho clk s hp fine (q.grid_estimates ho late fine p).1 ex mark 1
  obtain ⟨j,⟨r⟩,hj,small⟩ := (stage.and ((eventually_ge_atTop 1).and
    (Ball.periods_zero.eventually (gt_mem_nhds (half_pos ex.hit))))).exists
  exact ⟨r.m.m,gain r.w r.M,ex.β,half_pos (period_pos _),ex.hit,
    fun _ hn u => oneScale ho r small (by simpa using hj) u hn⟩
end Scope
end CutOverlaps.Lorentz
end
