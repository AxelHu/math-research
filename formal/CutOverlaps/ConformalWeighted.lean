import CutOverlaps.ConformalPrecision

/-! Quadratic forms on the null rays of the actual attractor, modulo their common kernel there. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Space E →ₗ[ℝ] Space E →ₗ[ℝ] E

variable [FiniteDimensional ℝ E]

def upgrade : Form E →ₗ[ℝ] (Space E →L[ℝ] Space E →L[ℝ] E) where
  toFun b := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Space E) (F' := E)).toLinearMap.comp b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K : Set E)

def sectionMap : Form E →ₗ[ℝ] C(↥K,E) where
  toFun b := ⟨fun x => b (ray (some x.val)) (ray (some x.val)), by
    have h : Continuous (fun x : K => ray (some x.val)) := by
      simp only [ray]; fun_prop
    exact ((upgrade b).continuous.comp h).clm_apply h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Family := (sectionMap K).range

theorem section_lift :
    ∃ L : Family K →ₗ[ℝ] Form E, ∀ v : Family K, sectionMap K (L v) = v.val := by
  obtain ⟨L,h⟩ := (sectionMap K).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (sectionMap K).surjective_rangeRestrict)
  exact ⟨L,fun v => congrArg Subtype.val (LinearMap.congr_fun h v)⟩

def cross (F G : Lift E) : Form E :=
  LinearMap.mk₂ ℝ (fun u v => (G.linear v).2.1 • (F.linear u).1 -
    (F.linear u).2.1 • (G.linear v).1)
    (by intros; simp only [map_add,Prod.fst_add,Prod.snd_add,smul_add,add_smul]; abel)
    (by intros; simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,
      smul_sub]; rw [smul_comm])
    (by intros; simp only [map_add,Prod.fst_add,Prod.snd_add,smul_add,add_smul]; abel)
    (by intros; simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,
      smul_sub]; rw [smul_comm _ ( _ : ℝ) ((G.linear _).1)])

variable {K} {F G : Lift E}

theorem cleared (a : F.forward K) (b : G.forward K) (x : K) :
    sectionMap K (cross F G) x =
      (F.weight (some x.val) * G.weight (some x.val)) •
        (evaluate F.act x.val - evaluate G.act x.val) := by
  let u := ray (some x.val)
  change (G.linear u).2.1 • (F.linear u).1 - (F.linear u).2.1 • (G.linear u).1 = _
  unfold u
  rw [F.action,G.action,F.eval_eq a x.property,G.eval_eq b x.property]
  simp only [ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,smul_smul,smul_sub]
  rw [mul_comm]

end SectionForm
end CutOverlaps.Lorentz
end

/-! Restriction to any one cylinder preserves the space of quadratic sections. Only the forward action on the compact set is needed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {K : Set E} {F G : Lift E}

def substitute (H : Lift E) : Form E →ₗ[ℝ] Form E where
  toFun b := b.compl₁₂ H.linear.toLinearMap H.linear.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem action (H : Lift E) (inv : H.forward K) (b : Form E) (x : K) :
    sectionMap K (substitute H b) x =
      (H.weight (some x.val))^2 •
        (sectionMap K b ⟨evaluate H.act x.val,H.eval_mem inv x.property⟩) := by
  change b (H.linear (ray (some x.val))) (H.linear (ray (some x.val))) =
    _ • (b (ray (some (evaluate H.act x.val))) (ray (some (evaluate H.act x.val))))
  rw [H.action,H.eval_eq inv x.property,map_smul,map_smul,LinearMap.smul_apply,smul_smul,sq]

theorem surj (H : Lift E) (inv : H.forward K) :
    ∃ P : Family K →ₗ[ℝ] Family K, Function.Surjective P ∧ ∀ b : Form E,
      P ((sectionMap K).rangeRestrict b) = (sectionMap K).rangeRestrict (substitute H b) := by
  obtain ⟨L,h⟩ := section_lift K
  let Q := (sectionMap K).rangeRestrict
  let P := Q.comp ((substitute H).comp L)
  have transfer (b : Form E) : P (Q b) = Q (substitute H b) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change sectionMap K (substitute H (L (Q b))) x = sectionMap K (substitute H b) x
    rw [action H inv,action H inv,h]
    rfl
  refine ⟨P,?_,transfer⟩
  intro v
  obtain ⟨b,rfl⟩ := (sectionMap K).surjective_rangeRestrict v
  refine ⟨Q (substitute H⁻¹ b), (transfer _).trans (congrArg Q ?_)⟩
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change b (H.linear.symm (H.linear x)) (H.linear.symm (H.linear y)) = _
  rw [H.linear.symm_apply_apply,H.linear.symm_apply_apply]

variable [CompactSpace K]

theorem section_floor (H : Lift E) (inv : H.forward K) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ F G : Lift E, ‖sectionMap K (cross F G)‖ ≤
      c * ‖sectionMap K (cross (F*H) (G*H))‖ := by
  obtain ⟨P,s,h⟩ := surj H inv
  let L := LinearEquiv.ofBijective P ⟨LinearMap.injective_iff_surjective.mpr s,s⟩
  let B := LinearMap.toContinuousLinearMap L.symm.toLinearMap
  obtain ⟨C,_,le⟩ := B.bound
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro F G
  let v := (sectionMap K).rangeRestrict (cross F G)
  have e : B (P v) = v := L.symm_apply_apply _
  have bound := le (P v)
  erw [e] at bound
  unfold v at bound
  erw [h] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end SectionForm
end CutOverlaps.Lorentz
end

/-! Bilinear estimates on the null cone in the product norm. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set E} [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] in
theorem square_bound {x y : E} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    dist (‖x‖^2/2) (‖y‖^2/2) ≤ B * dist x y := by
  rw [Real.dist_eq,←sub_div,sq_sub_sq,abs_div,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ ‖x‖ + ‖y‖),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have k : |‖x‖ - ‖y‖| ≤ dist x y := by
    rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
  nlinarith only [mul_le_mul (add_le_add hx hy) k (abs_nonneg _)
    (add_nonneg ((norm_nonneg x).trans hx) ((norm_nonneg y).trans hy))]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem rays_bound (h : IsCompact K) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ x ∈ K, ‖ray (some x)‖ ≤ M) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (ray (some x)) (ray (some y)) ≤ M * dist x y := by
  have cont : Continuous (fun x : E => ray (some x)) := by simp only [ray]; fun_prop
  obtain ⟨B,le⟩ := h.isBounded.exists_norm_le
  obtain ⟨C,bd⟩ := (h.image cont).isBounded.exists_norm_le
  let M := max 1 (max B C)
  have live : 1 ≤ M := le_max_left _ _
  refine ⟨M,live,fun x hx => (bd _ (mem_image_of_mem _ hx)).trans
    ((le_max_right B C).trans (le_max_right _ _)),fun x hx y hy => ?_⟩
  have big : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  simp only [ray,Prod.dist_eq,dist_self]
  have h₁ := le_mul_of_one_le_left (dist_nonneg (x := x) (y := y)) live
  exact max_le h₁ (max_le (dist_nonneg.trans h₁)
    (square_bound ((le x hx).trans big) ((le y hy).trans big)))

omit [FiniteDimensional ℝ E] in
theorem diagonal (b : Space E →L[ℝ] Space E →L[ℝ] E) {c : ℝ}
    (bd : ∀ u v, ‖b u v‖ ≤ c * ‖u‖ * ‖v‖) (hc : 0 ≤ c)
    {u v : Space E} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    dist (b u u) (b v v) ≤ 2*M*c * dist u v := by
  apply (dist_triangle _ (b u v) _).trans
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,←map_sub,←ContinuousLinearMap.sub_apply,←map_sub]
  have t := (bd u (u-v)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu hc) (norm_nonneg _))
  have s := (bd (u-v) v).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  linarith only [t,s]

end SectionForm
end CutOverlaps.Lorentz
end

/-! The product of the two denominators lies in the same restricted quadratic space as the cleared displacement. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {K I U : Set E} {F G : Lift E}

def denominator (F G : Lift E) (x : E) := F.weight (some x) * G.weight (some x)

omit [FiniteDimensional ℝ E] in
theorem denom_pos (F G : Lift E) (x : E) : 0 < denominator F G x :=
  mul_pos (F.pos _) (G.pos _)

def times (F G : Lift E) (w : E) : Form E :=
  LinearMap.mk₂ ℝ (fun u v => ((F.linear u).2.1 * (G.linear v).2.1) • w)
    (by intros; simp only [map_add,Prod.snd_add,Prod.fst_add,add_mul,add_smul])
    (by intros; simp only [map_smul,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,mul_assoc,mul_smul])
    (by intros; simp only [map_add,Prod.snd_add,Prod.fst_add,mul_add,add_smul])
    (by intros; simp only [map_smul,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]; rw [mul_left_comm,mul_smul])

theorem times_value (a : F.forward K) (b : G.forward K) (w : E) (x : K) :
    sectionMap K (times F G w) x = denominator F G x.val • w := by
  let u := ray (some x.val)
  change ((F.linear u).2.1 * (G.linear u).2.1) • w = _
  unfold u
  rw [F.action,G.action,F.eval_eq a x.property,G.eval_eq b x.property]
  simp only [denominator,ray,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,mul_one]

omit [FiniteDimensional ℝ E] in
theorem weight_le (c : Collar I U) (hf : F.forward U) {x y : E} (hx : x ∈ I) (hy : y ∈ I) :
    F.weight (some x) ≤ c.distortion * F.weight (some y) := by
  have le := c.compare F hf hy hx
  rw [Lift.scale,Lift.scale,←div_eq_mul_inv,le_div_iff₀ (F.pos _),inv_mul_le_iff₀ (F.pos _)] at le
  exact le.trans_eq (mul_comm _ _)

omit [FiniteDimensional ℝ E] in
theorem denom_le (c : Collar I U) (hf : F.forward U) (hg : G.forward U)
    {x y : E} (hx : x ∈ I) (hy : y ∈ I) :
    denominator F G x ≤ c.distortion^2 * denominator F G y := by
  rw [denominator,denominator,sq,mul_mul_mul_comm]
  exact mul_le_mul (weight_le c hf hx hy) (weight_le c hg hx hy) (G.pos _).le
    (mul_pos c.distortion_pos (F.pos _)).le

end SectionForm
end CutOverlaps.Lorentz
end

/-! A uniform relative Lipschitz estimate for restrictions, using a linear section rather than a polynomial norm on a surrounding ball. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem controlled {J X : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ J]
    (f : J →ₗ[ℝ] X) : ∃ C : ℝ, 0 < C ∧ ∀ b, ‖f b‖ ≤ C * ‖b‖ :=
  (LinearMap.toContinuousLinearMap f).bound

theorem trilinear {J X : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ J]
    (f : J →ₗ[ℝ] (X →L[ℝ] X →L[ℝ] E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ b u v, ‖f b u v‖ ≤ C * ‖b‖ * ‖u‖ * ‖v‖ := by
  obtain ⟨C,h,le⟩ := controlled (J := J) (X := X →L[ℝ] X →L[ℝ] E) f
  refine ⟨C,h,fun b u v => ?_⟩
  exact ((f b).le_opNorm₂ u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le b) (norm_nonneg _)) (norm_nonneg _))

variable [FiniteDimensional ℝ E] (K : Set E) [CompactSpace K]

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Form E, ∀ x y : K,
      dist (sectionMap K b x) (sectionMap K b y) ≤ C * ‖sectionMap K b‖ * dist x.val y.val := by
  obtain ⟨L,h⟩ := section_lift K
  obtain ⟨C,hc,bd⟩ := trilinear (upgrade.comp L)
  obtain ⟨M,hm,rayNorm,rayDist⟩ := rays_bound (isCompact_iff_compactSpace.mpr
    (inferInstance : CompactSpace K))
  have pos : 0 < M := one_pos.trans_le hm
  refine ⟨2*M*C*M,by positivity,fun b x y => ?_⟩
  let v := (sectionMap K).rangeRestrict b
  have eq : sectionMap K (L v) = sectionMap K b := h v
  have step : dist (sectionMap K (L v) x) (sectionMap K (L v) y) ≤
      2*M*(C*‖v‖) * dist (ray (some x.val)) (ray (some y.val)) :=
    diagonal (upgrade (L v)) (bd v) (by positivity) (rayNorm _ x.property) (rayNorm _ y.property)
  rw [eq] at step
  refine step.trans ((mul_le_mul_of_nonneg_left
    (rayDist _ x.property _ y.property) (by positivity)).trans_eq ?_)
  change 2*M*(C*‖sectionMap K b‖) * (M * dist x.val y.val) = _
  ring

end SectionForm
end CutOverlaps.Lorentz
end

/-! Weighted size and variation on a compact invariant set. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K I U : Set E} {F G : Lift E}
def delta (F G : Lift E) (x : E) := evaluate F.act x - evaluate G.act x

def bounded (K : Set E) (F G : Lift E) (r : ℝ) : Prop :=
  ∀ x ∈ K, dist (evaluate F.act x) (evaluate G.act x) ≤ r

theorem bounded.norm {r : ℝ} (small : bounded K F G r) {x : E} (hx : x ∈ K) :
    ‖delta F G x‖ ≤ r := (dist_eq_norm _ _).ge.trans (small x hx)

variable [FiniteDimensional ℝ E] [CompactSpace K] (c : Collar I U)
    (sub : K ⊆ I) (a : F.forward U) (b : G.forward U)
    {r : ℝ} (small : bounded K F G r)

omit [CompactSpace K] in
include c sub a b in
theorem cross_value (x : K) : sectionMap K (cross F G) x = denominator F G x.val • delta F G x.val :=
  cleared a b ⟨x.val,c.sub (sub x.property)⟩

include c sub a b small in
theorem cross_size (x : K) : ‖sectionMap K (cross F G)‖ ≤
    c.distortion^2 * denominator F G x.val * r := by
  have pos := denom_pos F G x.val
  have nn := (norm_nonneg _).trans (small.norm x.property)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  rw [cross_value c sub a b y,norm_smul,Real.norm_of_nonneg (denom_pos _ _ _).le]
  exact mul_le_mul (denom_le c a b (sub y.property) (sub x.property)) (small.norm y.property)
    (norm_nonneg _) (by positivity)

include c sub a b in
theorem times_size (x : K) {w : E} (unit : ‖w‖ = 1) :
    ‖sectionMap K (times F G w)‖ ≤ c.distortion^2 * denominator F G x.val := by
  have pos := denom_pos F G x.val
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  have eq : sectionMap K (times F G w) y = denominator F G y.val • w :=
    times_value a b w ⟨y.val,c.sub (sub y.property)⟩
  rw [eq,norm_smul,Real.norm_of_nonneg (denom_pos _ _ _).le,unit,mul_one]
  exact denom_le c a b (sub y.property) (sub x.property)

end SectionForm
end CutOverlaps.Lorentz
end

/-! Every difference of two admissible Möbius maps is uniformly Lipschitz on the attractor after division by its own size. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {K I U : Set E} {F G : Lift E}

def regular (K U : Set E) (C : ℝ) : Prop :=
  ∀ F G : Lift E, F.forward U → G.forward U → ∀ r, bounded K F G r →
    ∀ x ∈ K, ∀ y ∈ K, dist (delta F G x) (delta F G y) ≤ C*r*dist x y

theorem relative [Nontrivial E] (c : Collar I U) (sub : K ⊆ I) (compact : IsCompact K) :
    ∃ C, 0 < C ∧ regular K U C := by
  letI := isCompact_iff_compactSpace.mp compact
  obtain ⟨C,pc,lip⟩ := uniform K
  obtain ⟨w,unit⟩ := exists_norm_eq E (by norm_num : (0:ℝ) ≤ 1)
  have d := c.distortion_pos
  refine ⟨2*C*c.distortion^2,by positivity,?_⟩
  intro F G a b r small u hu v hv
  let x : K := ⟨u,hu⟩
  let y : K := ⟨v,hv⟩
  let D := denominator F G
  have pos : 0 < D u := denom_pos _ _ _
  have sz := cross_size c sub a b small x
  have first := lip (cross F G) x y
  rw [cross_value c sub a b,cross_value c sub a b] at first
  have second := lip (times F G w) x y
  have val (t : K) : sectionMap K (times F G w) t = D t.val • w :=
    times_value a b w ⟨t.val,c.sub (sub t.property)⟩
  rw [val,val,dist_eq_norm,← sub_smul,norm_smul,unit,mul_one] at second
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = dist (D u • delta F G u) (D u • delta F G v) := by
      rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg pos.le]
    _ ≤ dist (D u • delta F G u) (D v • delta F G v) +
        dist (D u • delta F G v) (D v • delta F G v) := by
      rw [dist_comm (D u • delta F G v)]
      exact dist_triangle _ _ _
    _ ≤ C * (c.distortion^2 * D u * r) * dist u v +
        (C * (c.distortion^2 * D u) * dist u v) * r := by
      apply add_le_add (first.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left sz pc.le) dist_nonneg))
      rw [dist_eq_norm,← sub_smul,norm_smul]
      exact mul_le_mul (second.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (times_size c sub a b x unit) pc.le) dist_nonneg))
        (small.norm hv) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end SectionForm
end CutOverlaps.Lorentz
end

/-! One additional letter costs at most a fixed factor in the sup norm of a difference. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {K I U : Set E} {F G : Lift E}

def cost (K U : Set E) (H : Lift E) (C : ℝ) :=
  ∀ F G : Lift E, F.forward U → G.forward U → ∀ r, bounded K (F*H) (G*H) r →
    bounded K F G (C*r)

theorem one_letter (c : Collar I U) (sub : K ⊆ I) (compact : IsCompact K) (live : K.Nonempty)
    (H : Lift E) (h : H.forward U) (inv : H.forward K) :
    ∃ C, 1 ≤ C ∧ cost K U H C := by
  letI := isCompact_iff_compactSpace.mp compact
  obtain ⟨L,hL,low⟩ := section_floor H inv
  obtain ⟨u,hu⟩ := live
  let x : K := ⟨u,hu⟩
  let v := evaluate H.act u
  have hv := H.eval_mem inv hu
  let C := L * c.distortion^2 * H.weight (some u)^2 * c.distortion^2
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro F G a b r small y hy
  have hr := (norm_nonneg _).trans (small.norm hu)
  have positive := denom_pos F G y
  have high := cross_size c sub (F.forward_mul a h) (G.forward_mul b h) small x
  have den : denominator (F*H) (G*H) x.val =
      H.weight (some u)^2 * denominator F G v := by
    unfold denominator v
    rw [Lift.weight_mul,Lift.weight_mul,H.eval_eq inv x.property]
    change _ = H.weight (some x.val)^2 * (F.weight (some (evaluate H.act x.val)) *
        G.weight (some (evaluate H.act x.val)))
    ring
  rw [den] at high
  have z := (sectionMap K (cross F G)).norm_coe_le_norm (⟨y,hy⟩ : K)
  rw [cross_value c sub a b,norm_smul,Real.norm_of_nonneg (denom_pos _ _ _).le] at z
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 C) hr)
  apply le_of_mul_le_mul_left _ positive
  rw [dist_eq_norm]
  refine z.trans ((low F G).trans ((mul_le_mul_of_nonneg_left high
    (zero_le_one.trans hL)).trans ?_))
  have p := zero_le_one.trans hL
  have upper : denominator F G v ≤ c.distortion^2 * denominator F G y :=
    denom_le c a b (sub hv) (sub hy)
  calc
    _ ≤ L * (c.distortion^2 * (H.weight (some u)^2 *
        (c.distortion^2 * denominator F G y)) * r) := by gcongr
    _ = _ := by unfold C; ring

end SectionForm
end CutOverlaps.Lorentz
end
