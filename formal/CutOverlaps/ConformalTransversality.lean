import CutOverlaps.ConformalChart
import Mathlib.Data.Set.Finite.List

/-! In full span a single length detects every pair of nonzero
directions by the restricted Lorentz action. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

def detecting (f : A → Lift E) (n : ℕ) : Prop :=
  ∀ u v : Space E, u ≠ 0 → v ≠ 0 → ∃ w : List A, w.length = n ∧
    pair u ((product f w).linear v) ≠ 0

theorem Core.detecting [FiniteDimensional ℝ E] [Nonempty A]
    (q : Core Ω f) (ho : o ∈ Ω) (span : hull (range (point f o)) = ⊤)
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) :
    ∃ N, ∀ n ≥ N, 2 ∣ n → Lorentz.detecting f n := by
  let K := range (point f o)
  have rich := q.rich ho rfl moves
  obtain ⟨d⟩ := hull_frame rich
  let h := q.range_forward ho
  have den := d.letters_dense f h rich (q.dense_words ho rfl d h rich moves)
  obtain ⟨N,g⟩ := Axis.mixed (axes_card rich) den
  let V : Space E → hull K := fun x => ⟨x,by rw [show hull K = ⊤ from span]; exact Submodule.mem_top⟩
  have ne (x : Space E) (hx : x ≠ 0) : d.coord (V x) ≠ 0 := by
    intro e
    exact hx (congrArg Subtype.val (d.coord_inj (e.trans d.coord.map_zero.symm)))
  refine ⟨N,?_⟩
  intro n hn en u v hu hv
  obtain ⟨w,l,e⟩ := g n hn en _ _ (ne u hu) (ne v hv)
  rw [d.read_coord,d.coord_pair,Complex.ofReal_ne_zero] at e
  exact ⟨w,l,e⟩

theorem pair_cont : Continuous (fun z : Space E × Space E => pair z.1 z.2) := by
  unfold pair
  fun_prop

theorem unit_pair_bound [FiniteDimensional ℝ E] (F : Lift E) (D : Set E) (compact : IsCompact D) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D, ∀ u ∈ Metric.sphere (0:Space E) 1,
      |pair u (F.linear (ray (some x)))| ≤ C := by
  let B := Metric.sphere (0:Space E) 1
  letI := FiniteDimensional.proper ℝ (Space E)
  have comp : IsCompact B := isCompact_sphere _ _
  let t := fun z : E × Space E => pair z.2 (F.linear (ray (some z.1)))
  have cont : Continuous t := pair_cont.comp (continuous_snd.prodMk
    (F.linear.continuous_of_finiteDimensional.comp (ray_cont.comp continuous_fst)))
  obtain ⟨M,b⟩ := isBounded_iff_forall_norm_le.mp (((compact.prod comp).image cont).isBounded)
  refine ⟨max M 1,one_pos.trans_le (le_max_right ..),?_⟩
  intro x hx u hu
  have l := b _ (mem_image_of_mem _ (show (x,u) ∈ D ×ˢ B from ⟨hx,hu⟩))
  rw [Real.norm_eq_abs] at l
  exact l.trans (le_max_left ..)

end CutOverlaps.Lorentz
end

/-! A finite family of normalized pairings has a positive minimum
over the product of two unit spheres. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

theorem finite_lower {X J : Type*} [TopologicalSpace X] {D : Set X}
    (compact : IsCompact D) (S : Finset J)
    (g : J → X → ℝ) (cont : ∀ j ∈ S, Continuous (g j))
    (pointwise : ∀ x ∈ D, ∃ j ∈ S, 0 < g j x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ D, ∃ j ∈ S, a ≤ g j x := by
  rcases D.eq_empty_or_nonempty with rfl|live
  · exact ⟨1,one_pos,by simp⟩
  have s : S.Nonempty := by
    obtain ⟨x,hx⟩ := live
    obtain ⟨j,hj,_⟩ := pointwise x hx
    exact ⟨j,hj⟩
  obtain ⟨x,hx,low⟩ := compact.exists_isMinOn live
    (Continuous.finset_sup'_apply s cont).continuousOn
  obtain ⟨j,hj,a⟩ := pointwise x hx
  refine ⟨_,a.trans_le (Finset.le_sup' (fun i => g i x) hj),?_⟩
  intro y hy
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' s (fun k => g k y)
  exact ⟨i,hi,(low hy).trans_eq e⟩

variable [FiniteDimensional ℝ E] [Finite A] {n : ℕ}

theorem detecting.uniform (d : detecting f n) :
    ∃ a : ℝ, 0 < a ∧ ∀ u v : Space E, ‖u‖ = 1 → v ≠ 0 →
      ∃ w : List A, w.length = n ∧ a * ‖v‖ ≤ |pair u ((product f w).linear v)| := by
  letI := FiniteDimensional.proper ℝ (Space E)
  have unit := isCompact_sphere (0:Space E) 1
  let S := (List.finite_length_eq A n).toFinset
  have mem (w : List A) : w ∈ S ↔ w.length = n := (Set.Finite.mem_toFinset _)
  let g := fun w : List A => fun z : Space E × Space E => |pair z.1 ((product f w).linear z.2)|
  have cont : ∀ w ∈ S, Continuous (g w) := fun w _ =>
    (pair_cont.comp (continuous_fst.prodMk
      ((product f w).linear.continuous_of_finiteDimensional.comp continuous_snd))).abs
  have ne (x : Space E) (hx : x ∈ Metric.sphere (0:Space E) 1) : x ≠ 0 := by
    intro eq
    simp [eq] at hx
  obtain ⟨a,pos,p⟩ := finite_lower (unit.prod unit) S g cont (by
    intro z hz
    obtain ⟨w,e,r⟩ := d _ _ (ne _ hz.1) (ne _ hz.2)
    exact ⟨w,(mem w).mpr e,abs_pos.mpr r⟩)
  refine ⟨a,pos,?_⟩
  intro u v hu hv
  let y := ‖v‖⁻¹ • v
  have hy : ‖y‖ = 1 := by
    rw [show y = ‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hv)]
  have unit_mem : (u,y) ∈ (Metric.sphere (0 : Space E) 1) ×ˢ (Metric.sphere (0 : Space E) 1) :=
    ⟨by simpa only [Metric.mem_sphere,dist_zero_right] using hu,
      by simpa only [Metric.mem_sphere,dist_zero_right] using hy⟩
  obtain ⟨w,hw,b⟩ := p (u,y) unit_mem
  refine ⟨w,(mem w).mp hw,?_⟩
  change a ≤ |pair u ((product f w).linear y)| at b
  have e : pair u ((product f w).linear v) =
      1 * ‖v‖ * pair u ((product f w).linear y) := by
    rw [←pair_smul,one_smul,←map_smul,show ‖v‖ • y = v from
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v]
  rw [e,one_mul,abs_mul,abs_norm,mul_comm]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

theorem upper_pairs [Nonempty A] (f : A → Lift E) (n : ℕ) (D : Set E) (compact : IsCompact D) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : List A, w.length = n → ∀ x ∈ D, ∀ u : Space E, ‖u‖ = 1 →
      |pair u ((product f w).linear (ray (some x)))| ≤ C := by
  let S := (List.finite_length_eq A n).toFinset
  have mem (w : List A) : w ∈ S ↔ w.length = n := Set.Finite.mem_toFinset _
  have live : S.Nonempty := ⟨List.replicate n (Classical.arbitrary A),
    (mem _).mpr List.length_replicate⟩
  choose C pos bd using fun w => unit_pair_bound (product f w) D compact
  obtain ⟨w,_,top⟩ := S.exists_max_image C live
  refine ⟨C w,pos _,?_⟩
  intro v hv x hx u hu
  exact (bd v x hx u (by simpa only [Metric.mem_sphere,dist_zero_right] using hu)).trans
    (top _ ((mem _).mpr hv))

end CutOverlaps.Lorentz
end

/-! The derivative of a normalized null ray, with its affine
correction. The Lorentz form gives a uniform lower norm bound for
all corrections simultaneously. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

def tangent (x : E) : E →L[ℝ] Space E :=
  (ContinuousLinearMap.id ℝ E).prod ((0 : E →L[ℝ] ℝ).prod (innerSL ℝ x))

theorem tangent_apply (x v : E) : tangent x v = (v,0,⟪x,v⟫) := rfl

theorem tangent_deriv (x : E) :
    HasFDerivAt (fun y => ray (some y)) (tangent x) x := by
  have h : HasFDerivAt (fun y : E => ‖y‖ ^ 2 / 2) (innerSL ℝ x) x := by
    have a := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul ((2:ℝ)⁻¹)
    convert a using 1
    · funext y
      rw [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    ext y
    simp [two_smul]
    ring
  exact (hasFDerivAt_id x).prodMk ((hasFDerivAt_const (1:ℝ) x).prodMk h)

theorem tangent_sq (x v : E) (a : ℝ) :
    pair (tangent x v + a • ray (some x)) (tangent x v + a • ray (some x)) = ‖v‖^2 := by
  simp only [tangent_apply,ray,pair,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm v x,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem pair_self_le (z : Space E) : pair z z ≤ 3 * ‖z‖ ^ 2 := by
  have a : ‖z.1‖ ≤ ‖z‖ := le_max_left ..
  have b : |z.2.1| ≤ ‖z‖ := (le_max_left ‖z.2.1‖ ‖z.2.2‖).trans (le_max_right ..)
  have c : |z.2.2| ≤ ‖z‖ := (le_max_right ‖z.2.1‖ ‖z.2.2‖).trans (le_max_right ..)
  rw [pair,real_inner_self_eq_norm_sq]
  nlinarith [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr a,
    (sq_le_sq.mpr (b.trans (le_abs_self _))),
    (sq_le_sq.mpr (c.trans (le_abs_self _))),sq_nonneg (z.2.1 + z.2.2)]

theorem tangent_lower (x v : E) (a : ℝ) :
    ‖v‖ ≤ 2 * ‖tangent x v + a • ray (some x)‖ := by
  have h := pair_self_le (tangent x v + a • ray (some x))
  rw [tangent_sq] at h
  nlinarith [norm_nonneg v,norm_nonneg (tangent x v + a • ray (some x))]

end CutOverlaps.Lorentz
end

/-! A finite block detects every affine observation of the image under an arbitrary Möbius prefix. The tangent covector has a uniform lower norm after pullback because its Lorentz square is fixed. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

theorem tangent_ray (x v y : E) : pair (tangent x v) (ray (some y)) = ⟪v,y-x⟫ := by
  simp [pair,tangent_apply,ray,inner_sub_right,real_inner_comm v x]

theorem Lift.covector (P : Lift E) (x v : E) :
    ‖v‖ ≤ 2 * ‖P.linear.symm (tangent x v)‖ := by
  have h := pair_self_le (P.linear.symm (tangent x v))
  rw [←P.preserves,LinearEquiv.apply_symm_apply] at h
  have e := tangent_sq x v 0
  rw [zero_smul,add_zero] at e
  rw [e] at h
  nlinarith only [h,norm_nonneg (P.linear.symm (tangent x v)),norm_nonneg v,
    sq_nonneg (‖P.linear.symm (tangent x v)‖)]

theorem Lift.read_edge (P G : Lift E) (x v : E) {y : E} (nz : (P*G).den y ≠ 0) :
    (P*G).scale (some y) * pair (P.linear.symm (tangent x v)) (G.linear (ray (some y))) =
      ⟪v,(P*G).value y - x⟫ := by
  rw [←P.preserves,P.linear.apply_symm_apply,←P.linear_mul,Lift.action,Lift.finite _ nz,
    pair_comm,show pair ((P * G).weight (some y) • ray (some ((P * G).value y))) (tangent x v) =
      (P * G).weight (some y) * pair (tangent x v) (ray (some ((P * G).value y))) from by
        rw [pair_comm,←one_smul ℝ (tangent x v),pair_smul,one_mul,one_smul],
    Lift.scale,inv_mul_cancel_left₀ ((P*G).pos _).ne',tangent_ray]

variable [FiniteDimensional ℝ E]

theorem detecting.edge {n : ℕ} [Finite A] [Nonempty A] (d : detecting f n) :
    ∃ a : ℝ, 0 < a ∧ ∀ P : Lift E, ∀ x v y : E,
      ∃ w : List A, w.length = n ∧ ((P * product f w).den y ≠ 0 →
        a * ‖v‖ * (P * product f w).scale (some y) ≤
          |⟪v,(P * product f w).value y - x⟫|) := by
  obtain ⟨c,hc,t⟩ := d.uniform
  refine ⟨c/2,by positivity,?_⟩
  intro P x v y
  let u := P.linear.symm (tangent x v)
  let z := ray (some y)
  have rz : 1 ≤ ‖z‖ := (le_max_left ‖(1:ℝ)‖ ‖z.2.2‖).trans (le_max_right ..) |>.trans'
    (by simp)
  have ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le rz)
  by_cases h : u = 0
  · have e := P.covector x v
    change ‖v‖ ≤ 2 * ‖u‖ at e
    rw [h,norm_zero,mul_zero] at e
    refine ⟨List.replicate n (Classical.arbitrary A),List.length_replicate,fun _ => ?_⟩
    rw [le_antisymm e (norm_nonneg v),mul_zero,zero_mul]
    exact abs_nonneg _
  have hn := norm_pos_iff.mpr h
  obtain ⟨w,l,bw⟩ := t (‖u‖⁻¹ • u) z (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn.ne']) ne
  let G := product f w
  have e : pair (‖u‖⁻¹ • u) (G.linear z) = ‖u‖⁻¹ * pair u (G.linear z) := by
    rw [←one_smul ℝ (G.linear z),pair_smul,mul_one]
    simp
  rw [e,abs_mul,abs_inv,abs_norm,←div_eq_inv_mul,le_div_iff₀ hn] at bw
  refine ⟨w,l,fun nz => ?_⟩
  rw [←P.read_edge G x v nz,abs_mul,abs_of_pos ((P*G).scale_pos _),mul_comm]
  apply mul_le_mul_of_nonneg_left _ ((P*G).scale_pos _).le
  have uv : ‖v‖ ≤ 2 * ‖u‖ := P.covector x v
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left uv hc.le,
    mul_le_mul_of_nonneg_right rz (mul_pos hc hn).le] : c/2*‖v‖ ≤ c*‖z‖*‖u‖) bw

end CutOverlaps.Lorentz
end

/-! Logarithmic scale derivatives as exact ratios of linear readings.
The signs match the reciprocal Lorentz weight convention. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open Filter Topology
namespace Lift
variable (F : Lift E) [FiniteDimensional ℝ E]

def denDiff (x : E) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ E (ℝ × ℝ)).comp
    (F.linear.toLinearMap.toContinuousLinearMap.comp (tangent x)))

theorem denDiff_apply (x v : E) : F.denDiff x v = (F.linear (tangent x v)).2.1 := rfl

theorem den_deriv (x : E) : HasFDerivAt F.den (F.denDiff x) x :=
  (F.linear.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp x (tangent_deriv x)).snd.fst

def field (x : E) := -(F.den x)⁻¹ • F.denDiff x

theorem field_apply (x v : E) : F.field x v = -(F.den x)⁻¹ * (F.linear (tangent x v)).2.1 := rfl

theorem log_deriv {x : E} (nz : F.den x ≠ 0) :
    HasFDerivAt (fun y => Real.log (F.scale (some y))) (F.field x) x := by
  rw [field,neg_smul]
  apply ((F.den_deriv x).log nz).neg.congr_of_eventuallyEq
  filter_upwards [(F.den_smooth x).continuousAt.eventually_ne nz] with y hy
  change Real.log (F.weight (some y))⁻¹ = -Real.log (F.den y)
  rw [Real.log_inv,F.den_eq (F.finite hy)]

theorem field_factor {x : E} (nz : F.den x ≠ 0) (v : E) (b : ℝ) :
    (F.linear (tangent x v + b • ray (some x))).2.1 = F.den x * (b - F.field x v) := by
  rw [field_apply,map_add,map_smul,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
  change _ + b * F.den x = _
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem backward_ne : F.linear.symm (ray none) ≠ 0 := by
  intro e
  have t : ray (none : Option E) = 0 := by rw [←F.linear.apply_symm_apply (ray none),e,map_zero]
  exact one_ne_zero (α := ℝ) (congrArg (fun v : Space E => v.2.2) t)

def row := ‖F.linear.symm (ray none)‖⁻¹ • F.linear.symm (ray none)

omit [FiniteDimensional ℝ E] in
theorem row_unit : ‖F.row‖ = 1 := by
  rw [row,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀
    (norm_ne_zero_iff.mpr F.backward_ne)]

omit [FiniteDimensional ℝ E] in
theorem row_pair (v : Space E) :
    pair F.row v = -(‖F.linear.symm (ray none)‖⁻¹) * (F.linear v).2.1 := by
  rw [row,←F.preserves,map_smul,F.linear.apply_symm_apply]
  simp [pair,ray]

theorem row_factor (G : Lift E) {x : E} (nz : (F*G).den x ≠ 0) (v : E) (b : ℝ) :
    pair F.row (G.linear (tangent x v + b • ray (some x))) =
      pair F.row (G.linear (ray (some x))) * (b - (F*G).field x v) := by
  rw [F.row_pair,F.row_pair,←F.linear_mul,←F.linear_mul,(F*G).field_factor nz,mul_assoc]
  rfl
end Lift

end CutOverlaps.Lorentz
end

/-! Uniform detection at a prescribed depth in every cylinder, measured at a single reference point of the core. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

variable [FiniteDimensional ℝ E] [Finite A] [Nonempty A]

theorem Core.step_lower (q : Core Ω f) (n : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ P w : List A, w.length = n → ∀ y ∈ q.I, ∀ z ∈ q.I,
      b * (product f P).scale (some z) ≤
        (product f P * product f w).scale (some y) := by
  obtain ⟨b,hb,_,d⟩ := q.lower
  have hd := q.c.distortion_pos
  refine ⟨b^n / q.c.distortion, by positivity,?_⟩
  intro P w l y hy z hz
  obtain ⟨p,hp,e⟩ := product_forward f q.acts w y hy
  rw [Lift.scale_mul,e,div_mul_eq_mul_div,div_le_iff₀ hd]
  have h := d w y hy
  rw [l] at h
  calc
    _ ≤ (product f w).scale (some y) *
        (q.c.distortion * (product f P).scale (some p)) :=
      mul_le_mul h (q.compare P hz hp) ((product f P).scale_pos _).le
        ((product f w).scale_pos _).le
    _ = _ := by ring

theorem detecting.reference {n : ℕ} (d : detecting f n) (q : Core Ω f) :
    ∃ a : ℝ, 0 < a ∧ ∀ P : List A, ∀ x v : E, ∀ y ∈ q.I, ∀ z ∈ q.I,
      ∃ w : List A, w.length = n ∧
        a * ‖v‖ * (product f P).scale (some z) ≤
          |⟪v,(product f P * product f w).value y - x⟫| := by
  obtain ⟨c,hc,t⟩ := d.edge
  obtain ⟨b,hb,l⟩ := q.step_lower n
  refine ⟨c*b,by positivity,?_⟩
  intro P x v y hy z hz
  obtain ⟨w,len,e⟩ := t (product f P) x v y
  have nz := (product f P * product f w).regular
    (Lift.forward_mul _ (product_forward _ q.acts P) (product_forward _ q.acts w)) hy
  refine ⟨w,len,le_trans ?_ (e nz)⟩
  rw [show c * b * ‖v‖ = c * ‖v‖ * b by ring,mul_assoc (c*‖v‖)]
  exact mul_le_mul_of_nonneg_left (l P w len y hy z hz) (by positivity)

end CutOverlaps.Lorentz
end
