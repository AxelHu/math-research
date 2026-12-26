import CutOverlaps.ConformalTaylor
import CutOverlaps.DerivativeGrid
import CutOverlaps.RotationWindows

/-! Take the strictly upper triangular entries of the relative rotation. The log scale is unrestricted. The forward map has norm at most one globally. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def chart (e : OrthonormalBasis ι ℝ E) (R : Rotor E) (S : Motion E) : Axes ι → ℝ
  | none => S.1.toAdd
  | some p => ⟪S.2 (e p.val.2),R (e p.val.1)⟫

theorem estimate_inner (x y : E) (hy : ‖y‖ = 1) : |⟪x,y⟫| ≤ ‖x‖ := by
  simpa only [hy,mul_one] using inner_abs x y

theorem read_bound (e : OrthonormalBasis ι ℝ E) (R : Rotor E) (S : Motion E)
    (p : {p : ι × ι // p.1 < p.2}) : |chart e R S (some p)| ≤ 1 := by
  exact (estimate_inner _ _ (by rw [R.norm_map,e.norm_eq_one])).trans_eq
    ((S.2.norm_map _).trans (e.norm_eq_one _))

theorem chart_lipschitz (e : OrthonormalBasis ι ℝ E) (R : Rotor E) (S T : Motion E) :
    ‖chart e R S - chart e R T‖ ≤ dist S T := by
  apply (pi_norm_le_iff_of_nonneg dist_nonneg).mpr
  intro p
  rw [Pi.sub_apply,Real.norm_eq_abs]
  cases p with
  | none => exact real_component _ _
  | some p =>
    rw [chart,chart,←inner_sub_left]
    refine (estimate_inner _ _ (by rw [R.norm_map,e.norm_eq_one])).trans ?_
    exact (rotor_apply S.2 T.2 _).trans ((by rw [e.norm_eq_one,mul_one] : _ =
      dist S.2 T.2).trans_le (rotor_component S T))

omit [LinearOrder ι] in
theorem chart_evaluation (e : OrthonormalBasis ι ℝ E) (b v : E)
    (i j : ι) : ⟪spin b v (e j),e i⟫ =
      ⟪v,e i⟫ * ⟪b,e j⟫ - ⟪b,e i⟫ * ⟪v,e j⟫ := by
  rw [spin,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  ring

theorem entry_error (S R : Rotor E) (u v w : E) (hw : ‖w‖ = 1) :
    |⟪S u,R w⟫ - ⟪v,w⟫| ≤ dist S R * ‖u‖ + ‖u-v‖ := by
  have e : ⟪S u,R w⟫ - ⟪v,w⟫ = ⟪S u - R u,R w⟫ + ⟪u-v,w⟫ := by
    rw [inner_sub_left,inner_sub_left,R.inner_map_map]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((estimate_inner _ _ ((R.norm_map _).trans hw)).trans
    (rotor_apply S R u)) (estimate_inner _ _ hw))

end Motion

end CutOverlaps.Lorentz
end

/-! The local chart error of a single recentered derivative test. Only the orthogonal part of the hidden string needs to be conditioned coarsely. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open Motion
namespace Collar
variable {I U : Set E} (c : Collar I U) (F G : Lift E) (h : F.forward U) (k : G.forward U)
variable {x y : E}

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable [FiniteDimensional ℝ E]

include c h k

theorem chart_taylor (hx : x ∈ I) (hy : y ∈ I) (e : OrthonormalBasis ι ℝ E)
    (R : Rotor E) (S : Motion E) :
    ‖chart e R (S * F.nudge G x y) - chart e R S -
      sketch e (F.orth x (F.gradient x-G.gradient x)) (F.orth x (y-x))‖ ≤
      dist S.2 R * (2*c.speed * ‖y-x‖) + c.curvature * ‖y-x‖^2 := by
  have a := c.speed_pos
  have b := c.curvature_pos
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Pi.sub_apply,Pi.sub_apply,Real.norm_eq_abs]
  cases j with
  | none =>
    rw [chart,chart,Prod.fst_mul,scalar_mul,add_sub_cancel_left,sketch,
      LinearIsometryEquiv.inner_map_map]
    exact (c.scalar_taylor F G h k hx hy).trans
      ((mul_le_mul_of_nonneg_right c.curvature_low (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity)))
  | some p =>
    rw [chart,chart,Prod.snd_mul,rotor_mul,←inner_sub_left,←map_sub,sketch,
      ←chart_evaluation]
    apply (entry_error _ _ _ _ _ (e.norm_eq_one _)).trans
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ dist_nonneg
      have l := rotor_apply (F.nudge G x y).2 (1 : Motion E).2 (e p.val.2)
      rw [e.norm_eq_one,mul_one] at l
      exact l.trans ((rotor_component _ _).trans (c.nudge_bound F G h k hx hy))
    · have l := c.rotor_taylor F G h k hx hy (e p.val.2)
      rw [e.norm_eq_one,mul_one] at l
      exact l
end Collar

end CutOverlaps.Lorentz
end

/-! Elementary norm comparisons, uniform in the choice of orthonormal basis and center. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
theorem vector_bound (e : OrthonormalBasis ι ℝ E) (x : E) {a : ℝ}
    (h : ∀ i, |⟪x,e i⟫| ≤ a) : ‖x‖ ≤ Fintype.card ι * a := by
  calc
    _ = ‖∑ i, ⟪e i,x⟫ • e i‖ := by rw [e.sum_repr']
    _ ≤ ∑ i, ‖⟪e i,x⟫ • e i‖ := norm_sum_le ..
    _ ≤ ∑ _i : ι, a := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,real_inner_comm,e.norm_eq_one,mul_one]
      exact h i
    _ = _ := by simp

omit [LinearOrder ι] in
theorem columns_bound (e : OrthonormalBasis ι ℝ E) (U V : Rotor E)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, ‖U (e i)-V (e i)‖ ≤ a) :
    dist U V ≤ Fintype.card ι * a := by
  apply rotor_le (by positivity)
  intro x
  calc
    _ = ‖∑ i, ⟪e i,x⟫ • (U (e i)-V (e i))‖ := by
      have expand (R : Rotor E) : ∑ i, ⟪e i,x⟫ • R (e i) = R x := by
        simpa only [map_sum,map_smul] using congrArg R (e.sum_repr' x)
      simp only [smul_sub,Finset.sum_sub_distrib,expand]
    _ ≤ ∑ i, ‖⟪e i,x⟫ • (U (e i)-V (e i))‖ := norm_sum_le ..
    _ ≤ ∑ _i : ι, a * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,real_inner_comm,mul_comm]
      exact mul_le_mul (h _) (estimate_inner _ _ (e.norm_eq_one _)) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]

omit [LinearOrder ι] in
theorem matrix_bound (e : OrthonormalBasis ι ℝ E) (R U V : Rotor E)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i j, |⟪U (e j)-V (e j),R (e i)⟫| ≤ a) :
    dist U V ≤ (Fintype.card ι : ℝ)^2 * a := by
  rw [sq,mul_assoc]
  apply columns_bound e _ _ (by positivity)
  intro j
  apply vector_bound (e.map R)
  intro i
  rw [OrthonormalBasis.map_apply]
  exact h _ _

theorem skew_defect (R U V : Rotor E) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪U x - V x,R y⟫ + ⟪U y - V y,R x⟫| ≤ (dist U R + dist V R) * dist U V := by
  have e : ⟪U x - V x,R y⟫ + ⟪U y - V y,R x⟫ =
      ⟪U x - V x,R y - U y⟫ + ⟪U y - V y,R x - V x⟫ := by
    rw [inner_sub_right,inner_sub_right,inner_sub_left _ _ (U y),
      inner_sub_left _ _ (V x),U.inner_map_map,V.inner_map_map,
      real_inner_comm (V x) (U y),real_inner_comm x y]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have b (S T P : Rotor E) (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      |⟪S v - T v,R w - P w⟫| ≤ dist P R * dist S T := by
    apply (inner_abs _ _).trans
    rw [mul_comm,norm_sub_rev (R w)]
    simpa only [hv,hw,mul_one] using mul_le_mul (rotor_apply P R w) (rotor_apply S T v)
      (norm_nonneg _) (mul_nonneg dist_nonneg (norm_nonneg _))
  rw [add_mul]
  exact add_le_add (b U V U x y hx hy) (b U V V y x hy hx)
end Motion

end CutOverlaps.Lorentz
end

/-! Uniform local inverse inequality in strictly upper triangular coordinates. Orthogonality bounds the symmetric part of the difference; absorbing it only requires a sufficiently small angular patch. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def factor (ι : Type*) [Fintype ι] : ℝ := (Fintype.card ι : ℝ)^2 + 1
def patch (ι : Type*) [Fintype ι] : ℝ := 1 / (4*factor ι)

theorem factor_ge (ι : Type*) [Fintype ι] : 1 ≤ factor ι :=
  le_add_of_nonneg_left (sq_nonneg _)

theorem factor_pos (ι : Type*) [Fintype ι] : 0 < factor ι :=
  one_pos.trans_le (factor_ge ι)

theorem patch_pos (ι : Type*) [Fintype ι] : 0 < patch ι :=
  div_pos one_pos (mul_pos (by norm_num) (factor_pos _))

theorem recover_skew (a b : ℝ) {D c : ℝ} (hd : |a+b| ≤ D)
    (hc : 0 ≤ c) (h : |a| ≤ c ∨ |b| ≤ c ∨ b = a) : |a| ≤ c + D := by
  rcases h with h|h|rfl
  · exact h.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hd))
  · have t := abs_sub (a+b) b
    rw [add_sub_cancel_right] at t
    linarith only [t,h,hd]
  rw [←two_mul,abs_mul,abs_of_pos zero_lt_two] at hd
  linarith only [hd,hc,abs_nonneg b]

theorem chart_upper (e : OrthonormalBasis ι ℝ E) (R : Rotor E) (S T : Motion E)
    {a : ℝ} (h : ‖chart e R S - chart e R T‖ ≤ a)
    {i j : ι} (ij : i < j) : |⟪S.2 (e j) - T.2 (e j),R (e i)⟫| ≤ a := by
  have b := (norm_le_pi_norm _ (some ⟨(i,j),ij⟩ : Axes ι)).trans h
  rw [inner_sub_left]
  exact b

theorem rotor_inverse (e : OrthonormalBasis ι ℝ E) (R : Rotor E) (S T : Motion E)
    (s : dist S.2 R ≤ patch ι) (t : dist T.2 R ≤ patch ι)
    {a : ℝ} (h : ‖chart e R S - chart e R T‖ ≤ a) :
    dist S.2 T.2 ≤ 2 * factor ι * a := by
  have ha := (norm_nonneg _).trans h
  have d := dist_nonneg (x := S.2) (y := T.2)
  have top : dist S.2 T.2 ≤ (Fintype.card ι : ℝ)^2 * (a+(patch ι + patch ι)*dist S.2 T.2) := by
    have p := patch_pos ι
    apply matrix_bound e R _ _ (by positivity)
    intro i j
    have b := skew_defect R S.2 T.2 (e.norm_eq_one j) (e.norm_eq_one i)
    apply recover_skew _ _ (b.trans (mul_le_mul_of_nonneg_right (add_le_add s t) d)) ha
    rcases lt_trichotomy i j with l|rfl|l
    · exact Or.inl (chart_upper e R S T h l)
    · exact Or.inr (Or.inr rfl)
    exact Or.inr (Or.inl (chart_upper e R S T h l))
  have p := patch_pos ι
  have stronger := top.trans (mul_le_mul_of_nonneg_right
    (show (Fintype.card ι : ℝ)^2 ≤ factor ι from le_add_of_nonneg_right zero_le_one)
    (by positivity))
  have q : factor ι * (patch ι + patch ι) = 1/2 := by
    have f := factor_pos ι
    unfold patch
    field_simp
    ring
  rw [mul_add,←mul_assoc (factor ι),q] at stronger
  linarith only [stronger]

theorem chart_inverse (e : OrthonormalBasis ι ℝ E) (R : Rotor E) (S T : Motion E)
    (s : dist S.2 R ≤ patch ι) (t : dist T.2 R ≤ patch ι)
    {a : ℝ} (h : ‖chart e R S - chart e R T‖ ≤ a) :
    dist S T ≤ 2 * factor ι * a := by
  rw [group_dist]
  refine max_le ?_ (rotor_inverse e R S T s t h)
  have b := (norm_le_pi_norm _ (none : Axes ι)).trans h
  exact le_trans b (le_mul_of_one_le_left ((norm_nonneg _).trans h)
    (by linarith only [factor_ge ι]))

end Motion

end CutOverlaps.Lorentz
end

/-! Uniform finite angular labels in the operator metric and global entries for quantization. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem net (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {δ : ℝ} (p : 0 < δ) :
    ∃ T : Finset (Rotor E), ∀ U : Rotor E, ∃ R ∈ T, dist U R ≤ δ := by
  letI := FiniteDimensional.proper ℝ (E →L[ℝ] E)
  have sub : Set.range (mat (E := E)) ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨U,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact (U.norm_map _).le
  obtain ⟨s,st,f,cover⟩ :=
    Metric.finite_approx_of_totallyBounded ((isCompact_closedBall _ _).totallyBounded.subset sub) δ p
  let r := Function.invFun (mat (E := E))
  refine ⟨f.toFinset.image r,?_⟩
  intro U
  obtain ⟨M,hs,lt⟩ := mem_iUnion₂.mp (cover (Set.mem_range_self U))
  refine ⟨r M,Finset.mem_image_of_mem _ (f.mem_toFinset.mpr hs),?_⟩
  change dist (mat U) (mat (r M)) ≤ δ
  rw [Function.invFun_eq (st hs)]
  exact (Metric.mem_ball.mp lt).le

abbrev Entries (ι : Type*) := Option (ι × ι)

def data (e : OrthonormalBasis ι ℝ E) (S : Motion E) : Entries ι → ℝ
  | none => S.1.toAdd
  | some p => ⟪S.2 (e p.2),e p.1⟫

omit [LinearOrder ι] in
theorem data_lip (e : OrthonormalBasis ι ℝ E) (S T : Motion E) (i : Entries ι) :
    |data e S i - data e T i| ≤ dist S T := by
  cases i with
  | none => exact real_component _ _
  | some p =>
    rw [data,data,←inner_sub_left]
    apply (estimate_inner _ _ (e.norm_eq_one _)).trans
    have b := rotor_apply S.2 T.2 (e p.2)
    rw [e.norm_eq_one,mul_one] at b
    exact b.trans (rotor_component S T)

omit [LinearOrder ι] in
theorem data_inverse (e : OrthonormalBasis ι ℝ E) (S T : Motion E) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ i, |data e S i - data e T i| ≤ a) :
    dist S T ≤ factor ι * a := by
  rw [group_dist]
  refine max_le ((h none).trans (le_mul_of_one_le_left ha (factor_ge ι))) ?_
  refine le_trans (matrix_bound e 1 _ _ ha ?_) (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) ha)
  intro i j
  rw [inner_sub_left]
  exact h (some (i,j))

end Motion

end CutOverlaps.Lorentz
end

/-! Global, finite records of a derivative. In particular, all comparisons of records can use the same global grid, independently of the local chart. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components
namespace Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

def record (e : OrthonormalBasis ι ℝ E) (n : ℕ) (g : X → Motion E) : Cells X :=
  grid n (fun x => data e (g x))

omit [LinearOrder ι] in
theorem record_eq (e : OrthonormalBasis ι ℝ E) (n : ℕ) (g : X → Motion E) (x y : X) :
    y ∈ (record e n g).atPoint x ↔ ∀ j, digit n 0 (data e (g y) j) =
      digit n 0 (data e (g x) j) :=
  funext_iff

omit [LinearOrder ι] in
theorem record_close (e : OrthonormalBasis ι ℝ E) {n : ℕ} {g : X → Motion E}
    {x y : X} (h : y ∈ (record e n g).atPoint x) :
    dist (g x) (g y) ≤ factor ι * period n := by
  apply data_inverse _ _ _ (period_pos _).le
  intro i
  exact Phase.close (((record_eq e n g x y).mp h i).symm)

open Dictionary.MetricCode Cells

omit [LinearOrder ι] in
theorem record_price [Nonempty X] (e : OrthonormalBasis ι ℝ E)
    (μ : Measure X) [IsFiniteMeasure μ] {B : Set X} (mb : MeasurableSet B)
    (n W : ℕ) {g : X → Motion E} {Y : Cells X}
    (near : ∀ x ∈ B, ∀ y ∈ B, y ∈ Y.atPoint x → dist (g x) (g y) ≤ W*period n) :
    Cells.entropy μ B (record e n g) Y ≤ μ.real B * Dictionary.Natural.fee (Entries ι) W :=
  Windows.box_price μ mb (fun x i => digit n 0 (data e (g x) i)) W (fun _ _ => Iff.rfl)
    (fun x hx y hy hxy i => Angles.neighbor ((data_lip e _ _ i).trans (near x hx y hy hxy)))

def clip (n L : ℕ) (x : ℝ) : Fin (2*L+1) :=
  ⟨min (2*L) (digit n 0 x + L).toNat,by omega⟩

theorem clip_eq {n L : ℕ} {x : ℝ} (h : |x| ≤ L * period n) :
    ((clip n L x).val : ℤ) = digit n 0 x + L := by
  have lo : digit n 0 0 ≤ digit n 0 x + L :=
    Angles.neighbor (by rw [zero_sub,abs_neg]; exact h)
  have hi : digit n 0 x ≤ digit n 0 0 + L :=
    Angles.neighbor (by rw [sub_zero]; exact h)
  have z : digit n 0 0 = 0 := by simp [digit]
  unfold clip
  dsimp only
  omega

theorem clip_close {n L : ℕ} {x y : ℝ} (hx : |x| ≤ L * period n) (hy : |y| ≤ L * period n)
    (eq : clip n L x = clip n L y) : |x-y| ≤ period n := by
  have a := clip_eq hx
  rw [eq,clip_eq hy] at a
  exact Phase.close (add_right_cancel a.symm)

end Motion

end CutOverlaps.Lorentz
end
