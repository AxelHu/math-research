import CutOverlaps.SurveyTranslation

/-! A real test from a set hit with unequal probabilities. The image of the positive set need not be measurable. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E]

variable {β c ε t : ℝ} {S : Set E}
open Metric

def tent (S : Set E) (t : ℝ) (x : E) := max 0 (t - infDist x S)

theorem tent_lip : LipschitzWith 1 (tent S t) := by
  have l : LipschitzWith 1 (fun x : E => t - infDist x S) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_left]
    exact (show LipschitzWith 1 (infDist · S) from lipschitz_infDist_pt S).dist_le_mul x y
  exact l.const_max _

theorem tent_le (h : 0 < t) (x : E) : |tent S t x| ≤ t := by
  rw [tent,abs_of_nonneg (le_max_left _ _)]
  exact max_le h.le (sub_le_self _ infDist_nonneg)

variable [MeasurableSpace E] [BorelSpace E] {X : Type*} [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {a b : X → E} {B : Set X}

theorem tent_int (h : 0 < t) (ha : Measurable a) :
    Integrable (fun x => tent S t (a x)) μ := by
  apply (integrable_const t).mono' (tent_lip.continuous.measurable.comp ha).aestronglyMeasurable
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact tent_le h _

theorem tent_low (h : 0 < t) (ha : Measurable a) (m : MeasurableSet B) :
    μ.real B * t ≤ ∫ x, tent (a '' B) t (a x) ∂μ := by
  rw [←smul_eq_mul,←integral_indicator_const t m]
  refine integral_mono ((integrable_const _).indicator m) (tent_int h ha) ?_
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    change t ≤ tent (a '' B) t (a x)
    rw [tent,infDist_zero_of_mem (mem_image_of_mem a hx),sub_zero]
    exact le_max_right _ _
  rw [indicator_of_notMem hx]
  exact le_max_left _ _

theorem tent_up (h : 0 < t) (hb : Measurable b) (ne : B.Nonempty) :
    (∫ y, tent (a '' B) t (b y) ∂μ) ≤ μ.real {y | ∃ x ∈ B, dist (b y) (a x) < t} * t := by
  let P := {y | 0 < tent (a '' B) t (b y)}
  have m : MeasurableSet P := measurableSet_lt measurable_const (tent_lip.continuous.measurable.comp hb)
  have sub : P ⊆ {y | ∃ x ∈ B, dist (b y) (a x) < t} := by
    intro y hy
    have lt : infDist (b y) (a '' B) < t :=
      sub_pos.mp ((lt_max_iff.mp hy).resolve_left (lt_irrefl _))
    obtain ⟨_,⟨x,hx,rfl⟩,v⟩ := (infDist_lt_iff (ne.image a)).mp lt
    exact ⟨x,hx,v⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (measureReal_mono sub) h.le)
  rw [←smul_eq_mul,←integral_indicator_const t m]
  refine integral_mono (tent_int h hb) ((integrable_const _).indicator m) ?_
  intro y
  by_cases hy : y ∈ P
  · rw [indicator_of_mem hy]
    exact (le_abs_self _).trans (tent_le h _)
  rw [indicator_of_notMem hy]
  exact le_of_not_gt hy
end Scope
end CutOverlaps.Lorentz
end

/-! A small test with a definite integral gap from a tubular inclusion on the attractor. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {β c ε t : ℝ} {S : Set E}
open Metric

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] {p : Process A}
    {Ψ Φ : E → E}
local notation "K₀" => range (Core.point f o)

def probe (f : A → Lift E) (o : E) (G : Lift E) (Φ : E → E) (y : Path A) :=
  Φ (G.value (Core.point f o y))

def Gap (p : Process A) (f : A → Lift E) (o : E) (G : Lift E)
    (Φ Ψ : E → E) (t b : ℝ) :=
  ∃ g : E → ℝ, LipschitzWith 1 g ∧ (∀ x, |g x| ≤ t) ∧
    b ≤ (∫ y, g (probe f o G Φ y) ∂p.law) - ∫ y, g (probe f o G Ψ y) ∂p.law

theorem gap (occ : spot p f o G v c β) (h : 0 < t) (pos : 0 < β)
    (ma : Measurable (probe f o G Φ)) (mb : Measurable (probe f o G Ψ))
    (lift : ∀ y ∈ K₀, ∀ x ∈ K₀, dist (Ψ (G.value y)) (Φ (G.value x)) < t →
      dist (G.value y + v) (G.value x) < c*‖v‖) :
    Gap p f o G Φ Ψ t (β/2*t) := by
  obtain ⟨B,m,large,small⟩ := occ
  have ne : B.Nonempty := by
    by_contra! h
    rw [h,measureReal_empty] at large
    linarith
  refine ⟨tent (probe f o G Φ '' B) t,tent_lip,tent_le h,?_⟩
  have left := (mul_le_mul_of_nonneg_right large h.le).trans (tent_low h ma m)
  have right := tent_up (a:=probe f o G Φ) (μ:=p.law) h mb ne
  have bound := right.trans (mul_le_mul_of_nonneg_right
    ((measureReal_mono (by
      rintro y ⟨x,hx,d⟩
      exact ⟨x,hx,lift _ (mem_range_self y) _ (mem_range_self x) d⟩)).trans small) h.le)
  linarith only [left,bound]
end Scope
end CutOverlaps.Lorentz
end

/-! A spatial lower bound for the derivative follows by taking limits on vertical lines in parameter space. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical NNReal
namespace CutOverlaps.Lorentz
namespace Scope
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {x y v : E}
    {Φ Δ : P × E → E} {D : P × E →L[ℝ] E} {c η ρ t d : ℝ}

def spatial (D : P × E →L[ℝ] E) : E →ₗ[ℝ] E :=
  D.toLinearMap.comp (LinearMap.inr ℝ P E)

theorem lower (h : HasStrictFDerivAt Φ D (a,x))
    (bound : ∀ᶠ y in 𝓝 x, d * dist y x ≤ dist (Φ (a,y)) (Φ (a,x))) (v : E) :
    d * ‖v‖ ≤ ‖spatial D v‖ := by
  have lim : Tendsto (fun r : ℝ => ‖r‖) atTop atTop :=
    tendsto_atTop_mono (fun r : ℝ => (le_abs_self r).trans (Real.norm_eq_abs r).ge) tendsto_id
  have move : Tendsto (fun r : ℝ => x + r⁻¹ • v) atTop (𝓝 x) := by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul_const v |>.const_add x
  apply ge_of_tendsto (h.hasFDerivAt.lim (0,v) (c:=id) lim).norm
  filter_upwards [move.eventually bound,eventually_gt_atTop 0] with r hr pos
  change d * dist (x + r⁻¹ • v) x ≤ _ at hr
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_inv,dist_eq_norm] at hr
  change d * ‖v‖ ≤ ‖r • (Φ ((a,x)+r⁻¹ • ((0,v) : P × E)) - Φ (a,x))‖
  rw [norm_smul,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (norm_nonneg r))
  have ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr pos.ne'
  field_simp
  exact le_rfl

theorem solve [FiniteDimensional ℝ E] (pos : 0 < d)
    (bd : ∀ v, d * ‖v‖ ≤ ‖spatial D v‖) {w : E} (ne : w ≠ 0) :
    ∃ v : E, 0 < ‖v‖ ∧ spatial D v = w := by
  have inj : Function.Injective (spatial D) := by
    intro u v eq
    by_contra dif
    have m := bd (u-v)
    rw [map_sub,eq,sub_self,norm_zero] at m
    exact (mul_pos pos (norm_pos_iff.mpr (sub_ne_zero.mpr dif))).not_ge m
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective inj w
  exact ⟨v,norm_pos_iff.mpr (fun z => ne (by rw [← hv,z,map_zero])),hv⟩
end Scope
end CutOverlaps.Lorentz
end

/-! Control a secant in the input by one displaced chord in the output. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical NNReal
namespace CutOverlaps.Lorentz
namespace Scope
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {x y v : E}
    {Φ Δ : P × E → E} {D : P × E →L[ℝ] E} {c η ρ t d : ℝ}

theorem absorb {L R : ℝ} (pl : 0 < d) (pc : 0 < c) (pr : 0 < R)
    (small : 4*η ≤ d) (tiny : 4*η ≤ c*d) (pos : 0 ≤ L)
    (h : d*L ≤ η*L + 2*η*R) : L < c*R := by
  apply lt_of_mul_lt_mul_left _ pl.le
  linarith only [h,mul_le_mul_of_nonneg_right small pos,mul_le_mul_of_nonneg_right tiny pr.le,
    mul_pos (mul_pos pc pl) pr]

theorem chord {L : E →ₗ[ℝ] E} {u w : E}
    (pl : 0 < d) (pc : 0 < c) (pv : 0 < ‖v‖)
    (small : 4*η ≤ d) (tiny : 4*η ≤ c*d) (pos : 0 < η)
    (lo : ∀ z, d * ‖z‖ ≤ ‖L z‖) (pt : 0 < t)
    (sec : ‖u - L (y-x)‖ ≤ η*‖y-x‖) (err : ‖w - L v‖ ≤ η*‖v‖/2)
    (close : ‖u + t • w‖ < η*‖v‖/2 * t) :
    dist (y+t • v) x < c * ‖t • v‖ := by
  rw [dist_eq_norm]
  have r : ‖t • v‖ = t*‖v‖ := by rw [norm_smul,Real.norm_of_nonneg pt.le]
  apply absorb pl pc (r.symm ▸ mul_pos pt pv) small tiny (norm_nonneg _)
  have a : ‖y-x‖ ≤ ‖y+t • v-x‖ + ‖t • v‖ := by
    convert norm_sub_le (y+t • v-x) (t • v) using 2
    abel
  refine (lo _).trans ?_
  have eq : L (y+t • v-x) = u+t • w - (u-L (y-x)) - t • (w-L v) := by
    rw [map_sub,map_add,map_smul,map_sub,smul_sub]
    abel
  have e : ‖t • (w-L v)‖ ≤ t*(η*‖v‖/2) := by
    rw [norm_smul,Real.norm_of_nonneg pt.le]
    exact mul_le_mul_of_nonneg_left err pt.le
  rw [eq]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  have s := sec.trans (mul_le_mul_of_nonneg_left a pos.le)
  rw [r] at s ⊢
  linarith only [close,s,e]
end Scope
end CutOverlaps.Lorentz
end

/-! Freeze the displacement in the source. The same vector works on a whole neighborhood of the parameter. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical NNReal
namespace CutOverlaps.Lorentz
namespace Scope
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {x y v : E}
    {Φ Δ : P × E → E} {D : P × E →L[ℝ] E} {c η ρ t d : ℝ}

def Shift (Φ Δ : P × E → E) (a : P) (t : ℝ) (x : E) :=
  Φ (a,x) + t • Δ (a,x)

theorem secants [FiniteDimensional ℝ E] (pc : 0 < c)
    (dif : HasStrictFDerivAt Φ D (a,x)) (pd : 0 < d)
    (bd : ∀ᶠ y in 𝓝 x, d * dist y x ≤ dist (Φ (a,y)) (Φ (a,x)))
    (ct : ContinuousAt Δ (a,x)) (alive : Δ (a,x) ≠ 0) :
    ∃ v : E, 0 < ‖v‖ ∧ ∃ r : ℝ, 0 < r ∧
      ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 x, ∀ b ∈ U, ∀ y ∈ V, ∀ z ∈ V, ∀ t : ℝ, 0 < t →
        dist (Shift Φ Δ b t y) (Φ (b,z)) < r*t → dist (y+t • v) z < c*‖t • v‖ := by
  have lo := lower dif bd
  obtain ⟨v,pv,eq⟩ := solve pd lo alive
  let η := min d (c*d)/4
  have pe : 0 < η := div_pos (lt_min pd (mul_pos pc pd)) (by norm_num)
  have small : 4*η ≤ d := by unfold η; linarith only [min_le_left d (c*d)]
  have tiny : 4*η ≤ c*d := by unfold η; linarith only [min_le_right d (c*d)]
  have pr := half_pos (mul_pos pe pv)
  obtain ⟨J,hj,lin⟩ := dif.approximates_deriv_on_nhds
    (c:=⟨η,pe.le⟩) (.inr pe)
  have cont := ct.preimage_mem_nhds (ball_mem_nhds _ pr)
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp (inter_mem hj cont)
  refine ⟨v,pv,_,pr,U,hu,V,hv,?_⟩
  intro b hb y hy z hz t pt h
  have yh := sub (show (b,y) ∈ U ×ˢ V from ⟨hb,hy⟩)
  have zh := sub (show (b,z) ∈ U ×ˢ V from ⟨hb,hz⟩)
  apply chord (u:=Φ (b,y)-Φ (b,z)) (w:=Δ (b,y)) pd pc pv small tiny pe lo pt
  · have s := lin _ yh.1 _ zh.1
    rw [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at s
    exact s
  · rw [eq,←dist_eq_norm]
    exact (mem_ball.mp yh.2).le
  rw [Shift,dist_eq_norm,add_sub_right_comm] at h
  exact h
end Scope
end CutOverlaps.Lorentz
end

/-! Any neighborhood of a coded point contains the image of the entire attractor under one nonempty prefix. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} {c β t : ℝ} {V : Set E} (q : Core Ω f) (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

include q ho

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Nonempty A] in
theorem cylinder (hx : x ∈ K₀) (hv : V ∈ 𝓝 x) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : Word A n, ∀ z ∈ K₀, (Pulse.word f u).value z ∈ V := by
  obtain ⟨w,rfl⟩ := hx
  obtain ⟨ε,pe,e⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨n,hn,small⟩ := ((eventually_gt_atTop 0).and
    (q.small.eventually (gt_mem_nhds pe))).exists
  refine ⟨n,hn,block 0 n w,?_⟩
  intro z hz
  apply e
  rw [evaluated (Pulse.insideU q _) (q.c.sub (q.range_inside ho hz)),Pulse.word,product_path]
  apply Metric.mem_ball.mpr
  have h := q.close n w (q.range_inside ho hz) (q.member ho (shift n w))
  rw [q.prefix_point ho] at h
  exact h.trans_lt small

omit [Nonempty A] in
theorem read {Φ : E → E} (ct : ContinuousOn Φ K₀) (go : G.forward K₀) :
    Measurable (probe f o G Φ) := by
  have m : Measurable (fun w => (⟨Core.point f o w,mem_range_self w⟩ : ↥K₀)) :=
    (q.point_measurable ho).subtype_mk
  have g : ContinuousOn (evaluate G.act) K₀ := fun _ h => (G.eval_cont go h).continuousWithinAt
  have c := ct.comp g (show MapsTo (evaluate G.act) K₀ K₀ from
    fun _ h => (evaluated go h) ▸ Pulse.value_in go h)
  have eq : probe f o G Φ = (K₀).restrict (Φ ∘ evaluate G.act) ∘
      (fun w => (⟨Core.point f o w,mem_range_self w⟩ : ↥K₀)) := by
    ext y
    exact congrArg Φ (evaluated go (mem_range_self y))
  rw [eq]
  exact (continuousOn_iff_continuous_restrict.mp c).measurable.comp m
end Scope
end CutOverlaps.Lorentz
end

/-! Detection by a finite list of prefixes is stable under finite unions and compact induction. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} {c β t : ℝ} {V : Set E} (q : Core Ω f) (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

variable {P : Type*} {B B' : Set P} {Φ Δ : P × E → E}

def Table (p : Process A) (f : A → Lift E) (o : E) (B : Set P) (Φ Δ : P × E → E) :=
  ∃ J : Finset (List A), ∃ r d ε : ℝ, 0 < r ∧ 0 < d ∧ 0 < ε ∧
    ∀ a ∈ B, ∀ t : ℝ, 0 < t → t < ε → ∃ w ∈ J,
      Gap p f o (product f w) (fun x => Φ (a,x)) (Shift Φ Δ a t) (r*t) (d*t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem Table.union (h : Table p f o B Φ Δ) (k : Table p f o B' Φ Δ) :
    Table p f o (B ∪ B') Φ Δ := by
  obtain ⟨J,r,d,ε,pr,pd,pe,a⟩ := h
  obtain ⟨L,s,e,δ,ps,pc,pl,b⟩ := k
  refine ⟨J ∪ L,max r s,min d e,min ε δ,lt_max_of_lt_left pr,lt_min pd pc,lt_min pe pl,?_⟩
  rintro u (hu|hu) t ht lt
  · obtain ⟨w,hw,g,l,bnd,gap⟩ := a u hu t ht (lt_min_iff.mp lt).1
    exact ⟨w,Finset.mem_union_left _ hw,g,l,
      fun x => (bnd x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le),
      (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le).trans gap⟩
  obtain ⟨w,hw,g,l,bnd,gap⟩ := b u hu t ht (lt_min_iff.mp lt).2
  exact ⟨w,Finset.mem_union_right _ hw,g,l,
    fun x => (bnd x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le).trans gap⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem Table.compact [TopologicalSpace P] (hb : IsCompact B)
    (h : ∀ a ∈ B, ∃ V ∈ 𝓝[B] a, Table p f o V Φ Δ) :
    Table p f o B Φ Δ := by
  refine hb.induction_on (p:=fun V => Table p f o V Φ Δ)
    ⟨∅,1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,fun _ ha => False.elim ha⟩ ?_
    (fun _ _ => Table.union) h
  rintro _ _ sub ⟨J,r,d,ε,pr,pd,pe,a⟩
  exact ⟨J,r,d,ε,pr,pd,pe,fun u hu => a u (sub hu)⟩
end Scope
end CutOverlaps.Lorentz
end

/-! On one parameter neighborhood all words in the finite table start with the same fixed prefix. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {p : Process A} {c β t : ℝ} {V : Set E} (q : Core Ω f) (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

variable {P : Type*} {B B' : Set P} {Φ Δ : P × E → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype A] in
theorem in_window (g : G.forward K) (h : F.forward K) (hx : x ∈ K)
    (r : ∀ z ∈ K, F.value z ∈ V) : (F*G).value x ∈ V := by
  have m := Pulse.value_in g hx
  have e : (F*G).value x = F.value (G.value x) := by
    apply Lift.value_eq
    rw [Lift.act_mul,G.eval_eq g hx,←evaluated g hx,F.eval_eq h m,evaluated h m]
  rw [e]
  exact r _ m

include q ho in
theorem neighborhood (detect : Detects f o p n c β) (pb : 0 < β)
    (pv : 0 < ‖v‖) {r : ℝ} (pr : 0 < r) (hx : x ∈ K₀) (hv : V ∈ 𝓝 x)
    (cts : ∀ a ∈ B, ContinuousOn (fun z => Φ (a,z)) K₀ ∧ ContinuousOn (fun z => Δ (a,z)) K₀)
    (lift : ∀ a ∈ B, ∀ y ∈ V, ∀ z ∈ V, ∀ t : ℝ, 0 < t →
        dist (Shift Φ Δ a t y) (Φ (a,z)) < r*t → dist (y+t • v) z < c*‖t • v‖) :
    Table p f o B Φ Δ := by
  obtain ⟨m,pm,u,h⟩ := cylinder (q:=q) (ho:=ho) hx hv
  obtain ⟨ε,pe,hits⟩ := detect m pm u
  let full := fun w : Word A n => List.ofFn u ++ List.ofFn w
  refine ⟨Finset.univ.image full,r,β/2*r,ε/‖v‖,pr,mul_pos (half_pos pb) pr,div_pos pe pv,?_⟩
  intro a ha t pt lt
  have e : ‖t • v‖ = t*‖v‖ := by rw [norm_smul,Real.norm_of_nonneg pt.le]
  obtain ⟨w,occ⟩ := hits (t • v) (e.symm ▸ mul_pos pt pv)
    (e.symm ▸ (lt_div_iff₀ pv).mp lt)
  refine ⟨full w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,?_⟩
  have fw : (Pulse.word f w).forward K₀ := product_forward f (q.range_forward ho) _
  have fu : (Pulse.word f u).forward K₀ := product_forward f (q.range_forward ho) _
  have ready : (Pulse.word f u * Pulse.word f w).forward K₀ :=
    (Pulse.word f u).forward_mul fu fw
  obtain ⟨ca,cb⟩ := cts a ha
  have cs : ContinuousOn (Shift Φ Δ a t) K₀ := ca.add (continuousOn_const.smul cb)
  rw [show product f (full w) = Pulse.word f u * Pulse.word f w from product_append _ _ _,mul_assoc]
  exact gap occ (mul_pos pr pt) pb (read (q:=q) (ho:=ho) ca ready) (read (q:=q) (ho:=ho) cs ready)
    (fun _ hy _ hz => lift _ ha _ (in_window fw fu hy h) _ (in_window fw fu hz h) t pt)
end Scope
end CutOverlaps.Lorentz
end

/-! Uniform detection over a compact family. It suffices to have a nonzero infinitesimal displacement at one point for each parameter. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {p : Process A} {c β t : ℝ} {V : Set E} (q : Core Ω f) (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {B B' : Set P} {Φ Δ : P × E → E}

def Active (K : Set E) (Φ Δ : P × E → E) (a : P) :=
  ContinuousOn (fun z => Φ (a,z)) K ∧ ContinuousOn (fun z => Δ (a,z)) K ∧
  ∃ x ∈ K, Δ (a,x) ≠ 0 ∧ ContinuousAt Δ (a,x) ∧
    (∃ D : P × E →L[ℝ] E, HasStrictFDerivAt Φ D (a,x)) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, d * dist y x ≤ dist (Φ (a,y)) (Φ (a,x))

include q ho in
theorem family (detect : Detects f o p n c β) (pc : 0 < c) (pb : 0 < β)
    (hb : IsCompact B) (h : ∀ a ∈ B, Active K₀ Φ Δ a) : Table p f o B Φ Δ := by
  apply Table.compact hb
  intro a ha
  obtain ⟨_,_,x,hx,nz,ct,⟨D,dif⟩,d,pd,bd⟩ := h a ha
  obtain ⟨v,pv,r,pr,U,hu,V,hv,lift⟩ := secants pc dif pd bd ct nz
  refine ⟨U ∩ B,inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin,?_⟩
  apply neighborhood (q:=q) (ho:=ho) detect pb pv pr hx hv
  · exact fun b e => ⟨(h b e.2).1,(h b e.2).2.1⟩
  exact fun b e => lift b e.1

theorem directions [Nonempty A] [Nontrivial E]
    (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x)
    (lt : q.localDimension ho p < (Module.finrank ℝ E : ℝ))
    (hb : IsCompact B) (h : ∀ a ∈ B, Active K₀ Φ Δ a) : Table p f o B Φ Δ := by
  obtain ⟨m,c,β,pc,pb,detect⟩ := separation ho hp span moves lt
  exact family q ho detect pc pb hb h
end Scope
end CutOverlaps.Lorentz
end
