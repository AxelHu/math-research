import CutOverlaps.SurveyCompactness

/-! The compact parameter set uses only a lower bound for the reference polynomial on the open unit ball. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {J : Frame E} {C : ℝ}

open MvPolynomial
variable {σ : Type*} [Fintype σ] {m : Finset (σ →₀ ℕ)}

variable [FiniteDimensional ℝ E] (e : Module.Basis σ ℝ E)

def anchored (e : Module.Basis σ ℝ E) (C : ℝ) (a : ArrayOf m) :=
  ∀ x : E, ‖x‖ < 1 → ∀ y : E, ‖y‖ < 1 → dist x y ≤ C * dist (value e a x) (value e a y)

def params (K : Set E) (e : Module.Basis σ ℝ E) (m : Finset (σ →₀ ℕ)) (C l : ℝ) :
    Set (Data E m) :=
  frames K C ×ˢ ({a | anchored e C a} ∩ Metric.closedBall (0 : ArrayOf m) C) ×ˢ
    ({b : ArrayOf m | l ≤ ‖b‖} ∩ Metric.closedBall 0 1)

theorem fix_second {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X × Y → Z} (c : Continuous g) (y : Y) :
    Continuous (fun x => g (x,y)) :=
  c.comp (continuous_id.prodMk continuous_const)

theorem eval_cont (x : E) : Continuous (fun a : ArrayOf m => value e a x) := by
  have c : Continuous (fun z : ArrayOf m × E => value e z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun z => (evaluate_at e z).continuousAt
  exact fix_second c x

theorem anchor_closed (C : ℝ) : IsClosed {a : ArrayOf m | anchored e C a} := by
  apply all_closed
  intro x
  apply all_closed
  intro _
  apply all_closed
  intro y
  apply all_closed
  intro _
  exact isClosed_le (continuous_const (y:=dist x y))
    (((eval_cont (m:=m) e x).dist (eval_cont e y)).const_mul C)

theorem compact_params (span : hull K = ⊤) (m : Finset (σ →₀ ℕ)) (C l : ℝ) :
    IsCompact (params K e m C l) := by
  letI := FiniteDimensional.proper ℝ (ArrayOf m)
  exact (compact_frames span C).prod
    (((isCompact_closedBall (0 : ArrayOf m) C).inter_left (anchor_closed e C)).prod
      ((isCompact_closedBall (0 : ArrayOf m) 1).inter_left
        (isClosed_le continuous_const continuous_norm)))
end Scope
end CutOverlaps.Lorentz
end

/-! A nonzero array survives in the normalized image of the attractor. No upper or lower Lipschitz bound on the perturbed polynomial is used. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {J : Frame E} {C : ℝ}

open MvPolynomial
variable {σ : Type*} [Fintype σ] {m : Finset (σ →₀ ℕ)}

variable [FiniteDimensional ℝ E] {l : ℝ} {e : Module.Basis σ ℝ E}

theorem fix_first {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X × Y → Z} {x : X} {y : Y} (c : ContinuousAt g (x,y)) :
    ContinuousAt (fun u => g (x,u)) y :=
  c.comp (continuousAt_const.prodMk continuousAt_id)

omit [FiniteDimensional ℝ E] in
theorem lower_poly (pc : 0 < C) (pj : Preserves J) (p : 0 < scaleAt J x)
    (small : ‖pointAt J x‖ ≤ 1/2) {a : ArrayOf m} (lo : anchored e C a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, r * dist y x ≤
      dist (value e a (pointAt J y)) (value e a (pointAt J x)) := by
  obtain ⟨d,pd,h⟩ := nearby pj p
  have c : ContinuousAt (pointAt J) x :=
    fix_first (smooth (z:=(J,x)) p.ne').continuousAt
  have lt : ‖pointAt J x‖ < 1 := by linarith
  refine ⟨d/C,div_pos pd pc,?_⟩
  filter_upwards [h,c.norm.eventually (gt_mem_nhds lt)] with y hy inside
  rw [div_mul_eq_mul_div,div_le_iff₀ pc,mul_comm _ C]
  exact hy.trans (lo _ inside _ lt)

omit [FiniteDimensional ℝ E] in
theorem assemble {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a : P} {Φ Δ : P × E → E}
    (act : ∀ y ∈ K, ContDiffAt ℝ 1 Φ (a,y) ∧ ContDiffAt ℝ 1 Δ (a,y))
    (hx : x ∈ K) (nx : Δ (a,x) ≠ 0)
    (lo : ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, r * dist y x ≤ dist (Φ (a,y)) (Φ (a,x))) :
    Active K Φ Δ a := by
  obtain ⟨ct,sh⟩ := act x hx
  refine ⟨?_,?_,x,hx,nx,sh.continuousAt,⟨_,ct.hasStrictFDerivAt one_ne_zero⟩,lo⟩
  · exact fun y hy => (fix_first (act y hy).1.continuousAt).continuousWithinAt
  exact fun y hy => (fix_first (act y hy).2.continuousAt).continuousWithinAt

theorem active {d : Coordinates K} (z : QuadricDense d) (span : hull K = ⊤)
    (pc : 0 < C) (pl : 0 < l) {a : Data E m} (ha : a ∈ params K e m C l) :
    Active K (left (m:=m) e) (move (m:=m) e) a := by
  have reg : ∀ x ∈ K, scaleAt a.1 x ≠ 0 := fun _ hx => (scalepos pc ha.1 hx).ne'
  have act := fun x hx => smooth_data e (u:=(a,x)) (reg x hx)
  have nz : a.2.2 ≠ 0 := norm_pos_iff.mp (pl.trans_le ha.2.2.1)
  obtain ⟨x,hx,nx⟩ := nonzero z span ha.1.1 reg e nz
  have h := lower_poly (e:=e) (a:=a.2.1) pc ha.1.1 (scalepos pc ha.1 hx) (half pc ha.1 hx) ha.2.1.1
  exact assemble (a:=a) (Φ:=left e) (Δ:=move e) act hx nx h
end Scope
end CutOverlaps.Lorentz
end

/-! A uniform finite test table for the entire family of normalized maps and bounded coefficient arrays. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {J : Frame E} {C : ℝ}

open MvPolynomial
variable {σ : Type*} [Fintype σ] {m : Finset (σ →₀ ℕ)}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [Nontrivial E] {p : Process A} {l : ℝ} (e : Module.Basis σ ℝ E)
    (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

theorem prepared (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x)
    (lt : q.localDimension ho p < (Module.finrank ℝ E : ℝ))
    (pc : 0 < C) (pl : 0 < l) (m : Finset (σ →₀ ℕ)) :
    Table p f o (params K₀ e m C l) (left e) (move e) := by
  have rich := q.rich ho rfl moves
  obtain ⟨d⟩ := hull_frame rich
  let inv := q.range_forward ho
  have z := d.projective rich f inv (q.dense_words ho rfl d inv rich moves)
  exact directions q ho hp span moves lt (compact_params e span m C l)
    (fun _ ha => active z span pc pl ha)

theorem witness (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x)
    (lt : q.localDimension ho p < (Module.finrank ℝ E : ℝ))
    (pc : 0 < C) (pl : 0 < l) (m : Finset (σ →₀ ℕ)) :
    ∃ D : Finset (List A), ∃ r d ε : ℝ, 0 < r ∧ 0 < d ∧ 0 < ε ∧
      ∀ F : Lift E, Normal K₀ C F → ∀ a b : ArrayOf m,
        anchored e C a → ‖a‖ ≤ C → l ≤ ‖b‖ → ‖b‖ ≤ 1 →
        ∀ t : ℝ, 0 < t → t < ε → ∃ w ∈ D,
          Gap p f o (product f w) (fun x => value e a (F.value x))
            (fun x => value e a (F.value x) + t • value e b (F.value x)) (r*t) (d*t) := by
  obtain ⟨D,r,d,ε,pr,pd,pe,ok⟩ := prepared e ho hp span moves lt pc pl m
  refine ⟨D,r,d,ε,pr,pd,pe,?_⟩
  intro F nf a b an ac bl bc t pt tl
  have mem : (frame F,a,b) ∈ params K₀ e m C l := by
    refine ⟨nf.member pc (q.rich ho rfl moves),⟨an,?_⟩,bl,?_⟩
    · exact Metric.mem_closedBall.mpr (by rwa [dist_zero_right])
    exact Metric.mem_closedBall.mpr (by rwa [dist_zero_right])
  exact ok _ mem t pt tl
end Scope
end CutOverlaps.Lorentz
end

/-! The direction table works at every small positive amplitude and with no bound on the inverse of the second polynomial. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {J : Frame E} {C : ℝ}

open MvPolynomial
variable {σ : Type*} [Fintype σ] {m : Finset (σ →₀ ℕ)}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [Nontrivial E] {p : Process A} {l : ℝ} (e : Module.Basis σ ℝ E)
    (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

def Usable (e : Module.Basis σ ℝ E) (C l t : ℝ) (n : ℕ)
    (P Q : σ → MvPolynomial σ ℝ) :=
  (∀ i, (P i).totalDegree ≤ n) ∧ (∀ i, (Q i).totalDegree ≤ n) ∧
  (∀ i j, |coeff j (P i)| ≤ C) ∧ (∀ i j, |coeff j (diff t P Q i)| ≤ 1) ∧
  (∃ i j, l ≤ |coeff j (diff t P Q i)|) ∧
  ∀ x : E, ‖x‖ < 1 → ∀ y : E, ‖y‖ < 1 →
    dist x y ≤ C * dist (applyPoly e P x) (applyPoly e P y)

theorem perturbations (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x)
    (lt : q.localDimension ho p < (Module.finrank ℝ E : ℝ))
    (pc : 0 < C) (pl : 0 < l) (n : ℕ) :
    ∃ D : Finset (List A), ∃ r d ε : ℝ, 0 < r ∧ 0 < d ∧ 0 < ε ∧
      ∀ F : Lift E, Normal K₀ C F → ∀ t : ℝ, 0 < t → t < ε →
      ∀ P Q, Usable e C l t n P Q → ∃ w ∈ D,
        Gap p f o (product f w) (applyPoly e P ∘ F.value)
          (applyPoly e Q ∘ F.value) (r*t) (d*t) := by
  obtain ⟨D,r,d,ε,pr,pd,pe,ok⟩ := witness e ho hp span moves lt pc pl (box σ n)
  refine ⟨D,r,d,ε,pr,pd,pe,?_⟩
  rintro F nf t pt tl P Q ⟨h,k,a,b,⟨i,j,low⟩,anc⟩
  have dek := bounded_degree t h k
  have an : anchored e C (encode n P) := by
    unfold anchored
    simp_rw [translate_poly e h]
    exact anc
  have hit := ok _ nf _ _ an (max_upper pc.le a)
    (low.trans (max_lower dek i j)) (max_upper zero_le_one b) t pt tl
  simp_rw [translate_poly e h,translate_poly e dek,combine e pt] at hit
  exact hit
end Scope
end CutOverlaps.Lorentz
end

/-! Affine normalization of any product is covered by the preceding family of lifts. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {J : Frame E} {C : ℝ}

open MvPolynomial
variable {σ : Type*} [Fintype σ] {m : Finset (σ →₀ ℕ)}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [Nontrivial E] {p : Process A} {l : ℝ} (e : Module.Basis σ ℝ E)
    (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

def adjust (G : Lift E) (v : E) (r : ℝ) (h : 0 < r) :=
  translation v * (dilation (E:=E) r h * G)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem adjust_at (g : G.forward K) (hx : x ∈ K) (v : E) {r : ℝ} (hr : 0 < r) :
    (adjust G v r hr).act (some x) = some (r • G.value x + v) := by
  rw [adjust,Lift.act_mul,Lift.act_mul,G.finite (G.regular g hx)]
  exact translation_some _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem adjusted (g : G.forward K) (v : E) {r : ℝ} (hr : 0 < r)
    (small : ∀ x ∈ K, ‖r • G.value x + v‖ ≤ 1/2)
    (lo : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ C * dist (r • G.value x + v) (r • G.value y + v))
    (hi : ∀ x ∈ K, ∀ y ∈ K, dist (r • G.value x + v) (r • G.value y + v) ≤ C * dist x y) :
    Normal K C (adjust G v r hr) ∧
    ∀ x ∈ K, (adjust G v r hr).value x = r • G.value x + v := by
  have eq := fun x (hx : x ∈ K) => Lift.value_eq _ (adjust_at g hx v hr)
  refine ⟨⟨?_,?_,?_,?_⟩,eq⟩
  · intro x hx
    rw [Lift.den_nonzero,adjust_at g hx]
    simp
  · intro x hx
    rw [eq x hx]
    exact small x hx
  · intro x hx y hy
    rw [eq x hx,eq y hy]
    exact lo x hx y hy
  intro x hx y hy
  rw [eq x hx,eq y hy]
  exact hi x hx y hy
end Scope
end CutOverlaps.Lorentz
end

/-! The signed gap in the two expectations gives the original integral of a difference. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {J : Frame E} {C : ℝ}

open MvPolynomial
variable {σ : Type*} [Fintype σ] {m : Finset (σ →₀ ℕ)}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [Nontrivial E] {p : Process A} {l : ℝ} (e : Module.Basis σ ℝ E)
    (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

include q ho in
omit [Nontrivial E] [Nonempty A] in
theorem test_measurable {P : σ → MvPolynomial σ ℝ} (h : ∀ i, (P i).totalDegree ≤ n)
    (nf : Normal K₀ C F) (w : List A) :
    Measurable (probe f o (product f w) (applyPoly e P ∘ F.value)) := by
  apply read (q:=q) (ho:=ho) _ (product_forward f (q.range_forward ho) _)
  have smooth : Continuous (applyPoly e P) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have c := fix_first (evaluate_at e (encode n P,x)).continuousAt
    simp_rw [translate_poly e h] at c
    exact c
  exact fun y hy => (smooth.continuousAt.comp
    (F.value_smooth (nf.finite y hy)).continuousAt).continuousWithinAt

include q ho in
omit [Nontrivial E] [Nonempty A] in
theorem test_integral {P Q : σ → MvPolynomial σ ℝ} (h : ∀ i, (P i).totalDegree ≤ n)
    (k : ∀ i, (Q i).totalDegree ≤ n) (nf : Normal K₀ C F) (w : List A)
    {g : E → ℝ} (lip : LipschitzWith 1 g) {t : ℝ} (size : ∀ z, |g z| ≤ t) :
    let X := fun y => F.value ((product f w).value (Core.point f o y))
    (∫ y, g (applyPoly e Q (X y)) - g (applyPoly e P (X y)) ∂p.law) =
      (∫ y, g (probe f o (product f w) (applyPoly e Q ∘ F.value) y) ∂p.law) -
      ∫ y, g (probe f o (product f w) (applyPoly e P ∘ F.value) y) ∂p.law := by
  have int (R : σ → MvPolynomial σ ℝ) (bounds : ∀ i, (R i).totalDegree ≤ n) :
      Integrable (fun y => g (probe f o (product f w) (applyPoly e R ∘ F.value) y)) p.law := by
    have m := test_measurable (q:=q) e ho bounds nf w
    exact (integrable_const t).mono' (lip.continuous.measurable.comp m).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact size _)
  exact integral_sub (int Q k) (int P h)
end Scope
end CutOverlaps.Lorentz
end

/-! A finite direction table for coefficient tests. The resolution parameter is real and the detecting function is 1-Lipschitz. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

variable {J : Frame E} {C : ℝ}

open MvPolynomial
variable {σ : Type*} [Fintype σ] {m : Finset (σ →₀ ℕ)}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [Nontrivial E] {p : Process A} {l : ℝ} (e : Module.Basis σ ℝ E)
    (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

theorem table (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x)
    (lt : q.localDimension ho p < (Module.finrank ℝ E : ℝ))
    (pc : 0 < C) (pl : 0 < l) (n : ℕ) :
    ∃ D : Finset (List A), ∃ r d : ℝ, 0 < r ∧ 0 < d ∧
      ∀ᶠ u : ℝ in atTop, ∀ F : Lift E, Normal K₀ C F →
      ∀ P Q, Usable e C l (tolerance u) n P Q → ∃ w ∈ D,
        ∃ g : E → ℝ, LipschitzWith 1 g ∧ (∀ x, |g x| ≤ r * tolerance u) ∧
          let X := fun y => F.value ((product f w).value (Core.point f o y))
          d * tolerance u ≤
            |∫ y, g (applyPoly e Q (X y)) - g (applyPoly e P (X y)) ∂p.law| := by
  obtain ⟨D,r,d,ε,pr,pd,pe,ok⟩ := perturbations e ho hp span moves lt pc pl n
  obtain ⟨k,small⟩ := (Ball.periods_zero.eventually (gt_mem_nhds pe)).exists
  refine ⟨D,r,d,pr,pd,?_⟩
  filter_upwards [eventually_ge_atTop (k:ℝ)] with u large
  intro F nf P Q pair
  obtain ⟨w,hw,g,lip,bnd,sep⟩ := ok F nf _ (tolerance_pos u)
    ((tolerance_anti large).trans_lt small) P Q pair
  refine ⟨w,hw,g,lip,bnd,?_⟩
  dsimp only
  rw [test_integral (q:=q) (p:=p) e ho pair.1 pair.2.1 nf w lip bnd,abs_sub_comm]
  exact sep.trans (le_abs_self _)
end Scope
end CutOverlaps.Lorentz
end
