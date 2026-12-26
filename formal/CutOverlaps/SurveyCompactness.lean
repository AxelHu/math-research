import CutOverlaps.SurveyDirections
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Two-point bounds control each Lorentz weight, even if they are known only on the attractor. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Scope
open NormedSpace Phase Components SectionForm Bearing Angles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}

abbrev Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Space E →L[ℝ] Space E
variable {J : Frame E} {C : ℝ}

structure Normal (K : Set E) (C : ℝ) (F : Lift E) : Prop where
  finite : ∀ x ∈ K, F.den x ≠ 0
  image : ∀ x ∈ K, ‖F.value x‖ ≤ 1/2
  lo : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ C * dist (F.value x) (F.value y)
  hi : ∀ x ∈ K, ∀ y ∈ K, dist (F.value x) (F.value y) ≤ C * dist x y

theorem Normal.pairwise (nf : Normal K C F) (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) :
    1 ≤ C^2 * (F.weight (some x) * F.weight (some y)) ∧
    F.weight (some x) * F.weight (some y) ≤ C^2 := by
  have eq := F.rays (some x) (some y)
  rw [F.finite (nf.finite _ hx),F.finite (nf.finite _ hy),pair_finite,pair_finite] at eq
  have e : F.weight (some x)*F.weight (some y) * dist (F.value x) (F.value y)^2 =
      dist x y ^ 2 := by linear_combination -2 * eq
  have pos := pow_pos (dist_pos.mpr ne) 2
  constructor
  · have h := pow_le_pow_left₀ dist_nonneg (nf.hi x hx y hy) 2
    rw [mul_pow] at h
    apply le_of_mul_le_mul_right _ pos
    rw [one_mul]
    conv_lhs => rw [←e]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_pos (F.pos (some x)) (F.pos (some y))).le
      _ = _ := by ring
  have h := pow_le_pow_left₀ dist_nonneg (nf.lo x hx y hy) 2
  rw [mul_pow] at h
  have pos' : 0 < dist (F.value x) (F.value y)^2 :=
    pos_of_mul_pos_right (e.symm ▸ pos) (mul_pos (F.pos _) (F.pos _)).le
  exact le_of_mul_le_mul_right (e.trans_le h) pos'

theorem triple {a b c C : ℝ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (p : 0 < C)
    (u : 1 ≤ C^2 * (a*b) ∧ a*b ≤ C^2) (v : 1 ≤ C^2 * (a*c) ∧ a*c ≤ C^2)
    (w : 1 ≤ C^2 * (b*c) ∧ b*c ≤ C^2) : 1 ≤ C^3 * a ∧ a ≤ C^3 := by
  have k := pow_pos p 3
  constructor
  · apply le_of_sq_le_sq _ (mul_pos k pa).le
    calc
      _ = (1:ℝ)*1 := by ring
      _ ≤ _ := mul_le_mul u.1 v.1 zero_le_one (by positivity)
      _ = (C^4 * a^2)*(b*c) := by ring
      _ ≤ (C^4 * a^2)*C^2 := mul_le_mul_of_nonneg_left w.2 (by positivity)
      _ = _ := by ring
  apply le_of_sq_le_sq _ k.le
  calc
    _ ≤ a^2 * (C^2 * (b*c)) := le_mul_of_one_le_right (sq_nonneg _) w.1
    _ = C^2 * ((a*b)*(a*c)) := by ring
    _ ≤ C^2 * (C^2*C^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul u.2 v.2 (by positivity) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem Normal.weights (nf : Normal K C F) (p : 0 < C) (rich : Rich K) (hx : x ∈ K) :
    1 ≤ C^3 * F.den x ∧ F.den x ≤ C^3 := by
  obtain ⟨y,hy,z,hz,a,b,c⟩ := rich.2 x hx
  rw [F.den_eq (F.finite (nf.finite x hx))]
  exact triple (F.pos _) (F.pos _) (F.pos _) p
    (nf.pairwise hx hy a) (nf.pairwise hx hz b) (nf.pairwise hy hz c)
end Scope
end CutOverlaps.Lorentz
end

/-! A closed family of linear representatives with controlled images of the spanning rays. -/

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

def scaleAt (J : Frame E) (x : E) := (J (ray (some x))).2.1

def pointAt (J : Frame E) (x : E) := (scaleAt J x)⁻¹ • (J (ray (some x))).1

def Preserves (J : Frame E) := ∀ u v : Space E, pair (J u) (J v) = pair u v

def frames (K : Set E) (C : ℝ) : Set (Frame E) :=
  {J | Preserves J ∧ ∀ x ∈ K, 1 ≤ C^3 * scaleAt J x ∧
    ‖J (ray (some x))‖ ≤ C^3 ∧ ‖(J (ray (some x))).1‖ ≤ scaleAt J x / 2}

theorem all_closed {ι : Sort*} {X : Type*} [TopologicalSpace X] {P : X → ι → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  simp only [setOf_forall]
  exact isClosed_iInter h

theorem closed (K : Set E) (C : ℝ) : IsClosed (frames K C) := by
  apply IsClosed.inter
  · apply all_closed
    intro u
    apply all_closed
    intro v
    apply isClosed_eq _ continuous_const
    unfold pair
    fun_prop
  apply all_closed
  intro x
  apply all_closed
  intro _
  have m : Continuous (fun L : Frame E => L (ray (some x))) := by fun_prop
  exact (isClosed_le (continuous_const (y:=(1:ℝ))) (m.snd.fst.const_mul (C^3))).inter
    ((isClosed_le m.norm (continuous_const (y:=C^3))).inter
      (isClosed_le m.fst.norm (m.snd.fst.div_const 2)))

omit [InnerProductSpace ℝ E] in
theorem norm_half (hx : ‖x‖ ≤ 1/2) : ‖ray (some x)‖ ≤ 1 := by
  rw [ray,Prod.norm_def,Prod.norm_def,norm_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact max_le (by linarith) (max_le le_rfl (by nlinarith [norm_nonneg x]))

variable [FiniteDimensional ℝ E]

def frame (F : Lift E) : Frame E := F.linear.toLinearMap.toContinuousLinearMap

theorem Normal.member (nf : Normal K C F) (p : 0 < C) (rich : Rich K) :
    frame F ∈ frames K C := by
  refine ⟨F.preserves,?_⟩
  intro x hx
  obtain ⟨lo,hi⟩ := nf.weights p rich hx
  refine ⟨lo,?_⟩
  have pos := F.pos (some x)
  have nz := nf.finite x hx
  have e : frame F (ray (some x)) = F.weight (some x) • ray (some (F.value x)) := by
    change F.linear _ = _
    rw [F.action,F.finite nz]
  rw [F.den_eq (F.finite nz)] at hi
  rw [show scaleAt (frame F) x = F.weight (some x) from F.den_eq (F.finite nz),e,
    norm_smul,Real.norm_of_nonneg pos.le,Prod.smul_fst,norm_smul,Real.norm_of_nonneg pos.le]
  exact ⟨(mul_le_of_le_one_right pos.le (norm_half (nf.image _ hx))).trans hi,
    by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (nf.image _ hx) pos.le⟩
end Scope
end CutOverlaps.Lorentz
end

/-! Control on a spanning set of rays suffices by uniform boundedness. -/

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

theorem uniform (span : hull K = ⊤) (C : ℝ) (u : Space E) :
    ∃ b : ℝ, ∀ J ∈ frames K C, ‖J u‖ ≤ b := by
  have m : u ∈ Submodule.span ℝ ((ray ∘ some) '' K) := by
    change u ∈ hull K
    rw [span]
    exact Submodule.mem_top
  induction m using Submodule.span_induction with
  | mem w h =>
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨C^3,fun _ h => (h.2 _ hx).2.1⟩
  | zero => exact ⟨0,fun J _ => by simp⟩
  | add u v _ _ a b =>
    obtain ⟨r,hr⟩ := a
    obtain ⟨s,hs⟩ := b
    refine ⟨r+s,fun J h => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hr _ h) (hs _ h))
  | smul a u _ h =>
    obtain ⟨r,hr⟩ := h
    refine ⟨‖a‖ * r,fun J j => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hr _ j) (norm_nonneg a)

theorem compact_frames [FiniteDimensional ℝ E] (span : hull K = ⊤) (C : ℝ) :
    IsCompact (frames K C) := by
  obtain ⟨b,hb⟩ := banach_steinhaus (g:=fun J : frames K C => J.val) (fun u => by
    obtain ⟨r,h⟩ := uniform span C u
    exact ⟨r,fun J => h _ J.property⟩)
  have small : Bornology.IsBounded (frames K C) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨b,fun J hj => hb ⟨J,hj⟩⟩
  letI := FiniteDimensional.proper ℝ (Frame E)
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨closed K C,small⟩
end Scope
end CutOverlaps.Lorentz
end

/-! The limiting representative is still onto. Its affine readings satisfy the exact chord identity. -/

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

theorem radical {u : Space E} (eq : ∀ v, pair u v = 0) : u = 0 := by
  obtain ⟨x,a,b⟩ := u
  have va := eq (0,0,1)
  have vb := eq (0,1,0)
  have vz := eq (x,0,0)
  simp [pair] at va vb vz
  exact Prod.ext vz (Prod.ext va vb)

theorem Preserves.onto [FiniteDimensional ℝ E] (pj : Preserves J) :
    Function.Surjective J := by
  apply LinearMap.surjective_of_injective (f:=J.toLinearMap)
  intro u v eq
  apply sub_eq_zero.mp
  apply radical
  intro w
  rw [←pj,map_sub,show J u = J v from eq,sub_self]
  simp [pair]

theorem Preserves.point (pj : Preserves J) (p : 0 < scaleAt J x) :
    J (ray (some x)) = scaleAt J x • ray (some (pointAt J x)) := by
  let v := J (ray (some x))
  have mem : pair v v = 0 := (pj _ _).trans (null _)
  have eq : ‖v.1‖^2 = 2 * v.2.1 * v.2.2 := by
    rw [pair,real_inner_self_eq_norm_sq] at mem
    linarith only [mem]
  change v = v.2.1 • ((v.2.1⁻¹ • v.1,1,‖v.2.1⁻¹ • v.1‖^2/2) : Space E)
  have q : 0 < v.2.1 := p
  refine Prod.ext (smul_inv_smul₀ q.ne' _).symm (Prod.ext (mul_one _).symm ?_)
  change v.2.2 = v.2.1 * _
  rw [norm_smul,norm_inv,Real.norm_of_nonneg q.le,mul_pow,eq]
  field_simp

theorem Preserves.chords (pj : Preserves J) (p : 0 < scaleAt J x) (r : 0 < scaleAt J y) :
    dist x y ^ 2 = scaleAt J x * scaleAt J y * dist (pointAt J x) (pointAt J y)^2 := by
  have a := pj (ray (some x)) (ray (some y))
  rw [pj.point p,pj.point r,pair_smul,pair_finite,pair_finite] at a
  linear_combination 2 * a
end Scope
end CutOverlaps.Lorentz
end

/-! Polynomial density survives passage to a limiting normalized linear representative. -/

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

variable [FiniteDimensional ℝ E] {σ : Type*} [Fintype σ]
open MvPolynomial

theorem dense_image {d : Coordinates K} (z : QuadricDense d) (span : hull K = ⊤)
    (pj : Preserves J) (regular : ∀ x ∈ K, scaleAt J x ≠ 0)
    (e : Module.Basis σ ℝ E) (P : MvPolynomial σ ℝ)
    (zero : ∀ x ∈ K, eval (e.equivFun (pointAt J x)) P = 0) : P = 0 := by
  let L := J.toLinearMap.comp (hull K).subtype
  let a := (LinearMap.fst ℝ E (ℝ × ℝ)).comp L
  let b := (LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.snd ℝ E (ℝ × ℝ)).comp L)
  let f := fun i => (e.coord i).comp a
  have vanish : ∀ x : K, eval (fun i => f i (pointRay x.property) / b (pointRay x.property)) P = 0 := by
    intro x
    convert zero x.val x.property using 2
    apply congrArg (eval (σ:=σ) (R:=ℝ))
    funext i
    change e.coord i ((J (ray (some x.val))).1) / scaleAt J x.val =
      e.coord i ((scaleAt J x.val)⁻¹ • (J (ray (some x.val))).1)
    rw [map_smul,smul_eq_mul,div_eq_inv_mul]
  apply MvPolynomial.funext
  intro c
  obtain ⟨y,rfl⟩ := e.equivFun.surjective c
  obtain ⟨u,eu⟩ := pj.onto (ray (some y))
  let v : hull K := ⟨u,by rw [span]; exact Submodule.mem_top⟩
  have bv : b v = 1 := congrArg (fun w => w.2.1) eu
  have iso : restrictedForm K v v = 0 := by
    change pair u u = 0
    rw [←pj,eu,null]
  have eq : (fun i => f i v / b v) = e.equivFun y := by
    funext i
    rw [bv,div_one]
    exact congrArg (fun w => e.coord i w.1) eu
  rw [map_zero,←eq]
  exact z.real_ratio P f b (fun x => regular _ x.property) vanish iso (by rw [bv]; norm_num)
end Scope
end CutOverlaps.Lorentz
end

/-! Affine readings of frame parameters have a uniform lower chord bound near every point of the attractor. -/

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

theorem scalepos (p : 0 < C) (h : J ∈ frames K C) (hx : x ∈ K) :
    0 < scaleAt J x :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (h.2 _ hx).1) (pow_pos p 3).le

theorem half (p : 0 < C) (h : J ∈ frames K C) (hx : x ∈ K) :
    ‖pointAt J x‖ ≤ 1/2 := by
  have a := scalepos p h hx
  rw [pointAt,norm_smul,norm_inv,Real.norm_of_nonneg a.le,inv_mul_le_iff₀ a,mul_one_div]
  exact (h.2 _ hx).2.2

theorem smooth {z : Frame E × E} (p : scaleAt z.1 z.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun w : Frame E × E => pointAt w.1 w.2) z := by
  have a : ContDiffAt ℝ 1 (fun w : Frame E × E => ray (some w.2)) z :=
    contDiffAt_snd.prodMk (contDiffAt_const.prodMk ((contDiffAt_snd.norm_sq ℝ).div_const 2))
  have h := contDiffAt_fst.clm_apply a
  exact (h.snd.fst.inv p).smul h.fst

theorem nearby (pj : Preserves J) (p : 0 < scaleAt J x) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, d * dist y x ≤ dist (pointAt J y) (pointAt J x) := by
  have k : ContinuousAt (scaleAt J) x := by
    unfold scaleAt
    simp only [ray]
    fun_prop
  let a := scaleAt J x + 1
  have pa : 0 < a := by unfold a; linarith
  refine ⟨a⁻¹,inv_pos.mpr pa,?_⟩
  have up : scaleAt J x < a := lt_add_one _
  filter_upwards [k.eventually (lt_mem_nhds p),k.eventually (gt_mem_nhds up)] with y py uy
  rw [inv_mul_le_iff₀ pa]
  apply le_of_sq_le_sq _ (mul_nonneg pa.le dist_nonneg)
  rw [pj.chords py p,mul_pow,sq a]
  exact mul_le_mul_of_nonneg_right (mul_le_mul uy.le up.le p.le pa.le) (sq_nonneg _)
end Scope
end CutOverlaps.Lorentz
end

/-! Finite coefficient arrays and their exact polynomial interpretation in a basis. -/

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

abbrev ArrayOf {σ : Type*} (m : Finset (σ →₀ ℕ)) := σ → ↥m → ℝ

def poly (a : ArrayOf m) (i : σ) : MvPolynomial σ ℝ :=
  ∑ j : ↥m, monomial j.val (a i j)

omit [Fintype σ] in
theorem recover (a : ArrayOf m) (i : σ) (j : ↥m) :
    coeff j.val (poly a i) = a i j := by
  unfold poly
  rw [coeff_sum]
  simp [coeff_monomial]

def value (e : Module.Basis σ ℝ E) (a : ArrayOf m) (x : E) :=
  e.equivFun.symm (fun i => eval (e.equivFun x) (poly a i))

theorem entry (e : Module.Basis σ ℝ E) (a : ArrayOf m) (x : E) (i : σ) :
    e.equivFun (value e a x) i = eval (e.equivFun x) (poly a i) := by
  rw [value,LinearEquiv.apply_symm_apply]

theorem formula (e : Module.Basis σ ℝ E) (a : ArrayOf m) (x : E) :
    value e a x = e.equivFun.symm
      (fun i => ∑ j : ↥m, a i j * ∏ k, (e.coord k x) ^ (j.val k)) := by
  unfold value
  apply congrArg e.equivFun.symm
  funext i
  rw [poly,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem nonzero [FiniteDimensional ℝ E] {d : Coordinates K} (z : QuadricDense d)
    (span : hull K = ⊤) (pj : Preserves J) (reg : ∀ x ∈ K, scaleAt J x ≠ 0)
    (e : Module.Basis σ ℝ E) {a : ArrayOf m} (ne : a ≠ 0) :
    ∃ x ∈ K, value e a (pointAt J x) ≠ 0 := by
  by_contra! zero
  apply ne
  funext i j
  have h : poly a i = 0 := by
    apply dense_image z span pj reg e
    intro x hx
    rw [←entry,zero x hx,map_zero]
    rfl
  rw [←recover a i j,h,coeff_zero]
  rfl
end Scope
end CutOverlaps.Lorentz
end

/-! Every polynomial of bounded total degree can be encoded on one fixed finite set of exponents. -/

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

def box (σ : Type*) [Fintype σ] (D : ℕ) : Finset (σ →₀ ℕ) :=
  Finset.univ.image (fun t : σ → Fin (D+1) =>
    (Finsupp.equivFunOnFinite.symm (fun i => (t i).val) : σ →₀ ℕ))

theorem contained {P : MvPolynomial σ ℝ} (h : P.totalDegree ≤ n) :
    P.support ⊆ box σ n := by
  intro s hs
  have l (i : σ) : s i ≤ n :=
    (monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree P i).trans h)
  refine Finset.mem_image.mpr ⟨fun i => ⟨s i,Nat.lt_succ_of_le (l i)⟩,Finset.mem_univ _,?_⟩
  exact Finsupp.ext fun _ => rfl

def encode (n : ℕ) (P : σ → MvPolynomial σ ℝ) : ArrayOf (box σ n) :=
  fun i j => coeff j.val (P i)

theorem decode {P : σ → MvPolynomial σ ℝ} (h : ∀ i, (P i).totalDegree ≤ n) (i : σ) :
    poly (encode n P) i = P i := by
  unfold poly encode
  rw [Finset.sum_coe_sort (box σ n) (fun j => monomial j (coeff j (P i)))]
  refine Eq.trans ?_ (as_sum (P i)).symm
  symm
  apply Finset.sum_subset (contained (h i))
  intro j _ hj
  rw [notMem_support_iff.mp hj,map_zero]

theorem max_upper {P : σ → MvPolynomial σ ℝ} (C₀ : 0 ≤ C)
    (h : ∀ i j, |coeff j (P i)| ≤ C) :
    ‖encode n P‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg C₀).mpr fun i => (pi_norm_le_iff_of_nonneg C₀).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  exact h _ _

theorem max_lower {P : σ → MvPolynomial σ ℝ} (h : ∀ i, (P i).totalDegree ≤ n)
    (i : σ) (j : σ →₀ ℕ) : |coeff j (P i)| ≤ ‖encode n P‖ := by
  by_cases hj : j ∈ (P i).support
  · rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm (encode n P i) (⟨j,contained (h i) hj⟩ : ↥(box σ n))).trans
      (norm_le_pi_norm (encode n P) i)
  rw [notMem_support_iff.mp hj,abs_zero]
  exact norm_nonneg _
end Scope
end CutOverlaps.Lorentz
end

/-! Evaluation in moving coefficients and on moving affine images is jointly smooth. -/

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

theorem evaluate_at (u : ArrayOf m × E) :
    ContDiffAt ℝ 1 (fun z : ArrayOf m × E => value e z.1 z.2) u := by
  simp_rw [formula]
  apply ContDiffAt.comp u (g:=e.equivFun.symm)
  · exact e.equivFun.symm.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.mul
  · exact contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_fst i) j
  apply contDiffAt_prod
  intro k _
  exact ((e.coord k).toContinuousLinearMap.contDiff.contDiffAt.comp u contDiffAt_snd).pow _

abbrev Data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : Type*} (m : Finset (σ →₀ ℕ)) := Frame E × ArrayOf m × ArrayOf m

def left (u : Data E m × E) := value e u.1.2.1 (pointAt u.1.1 u.2)
def move (u : Data E m × E) := value e u.1.2.2 (pointAt u.1.1 u.2)

theorem smooth_data {u : Data E m × E} (reg : scaleAt u.1.1 u.2 ≠ 0) :
    ContDiffAt ℝ 1 (left (m:=m) e) u ∧ ContDiffAt ℝ 1 (move (m:=m) e) u := by
  have h : ContDiffAt ℝ 1 (fun w : Data E m × E => pointAt w.1.1 w.2) u :=
    (smooth (z:=(u.1.1,u.2)) reg).comp u (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have l : ContDiffAt ℝ 1 (fun w : Data E m × E => w.1.2.1) u := by fun_prop
  have r : ContDiffAt ℝ 1 (fun w : Data E m × E => w.1.2.2) u := by fun_prop
  have s := (evaluate_at e (m:=m) (u.1.2.1,pointAt u.1.1 u.2)).comp u (l.prodMk h)
  have t := (evaluate_at e (m:=m) (u.1.2.2,pointAt u.1.1 u.2)).comp u (r.prodMk h)
  exact ⟨s,t⟩
end Scope
end CutOverlaps.Lorentz
end

/-! Write the scaled difference of two vector polynomials in ordinary monomial coordinates. -/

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

def applyPoly (e : Module.Basis σ ℝ E) (P : σ → MvPolynomial σ ℝ) (x : E) :=
  e.equivFun.symm (fun i => eval (e.equivFun x) (P i))

theorem translate_poly (e : Module.Basis σ ℝ E) {P : σ → MvPolynomial σ ℝ}
    (h : ∀ i, (P i).totalDegree ≤ n) (x : E) :
    value e (encode n P) x = applyPoly e P x := by
  unfold value applyPoly
  simp_rw [decode h]

def diff (t : ℝ) (P Q : σ → MvPolynomial σ ℝ) (i : σ) :=
  MvPolynomial.C (t⁻¹) * (Q i - P i)

omit [Fintype σ] in
theorem bounded_degree {P Q : σ → MvPolynomial σ ℝ} (t : ℝ)
    (h : ∀ i, (P i).totalDegree ≤ n) (k : ∀ i, (Q i).totalDegree ≤ n) (i : σ) :
    (diff t P Q i).totalDegree ≤ n := by
  unfold diff
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  rw [sub_eq_add_neg,show -(P i) = MvPolynomial.C (-1) * P i by simp]
  refine (totalDegree_add _ _).trans (max_le (k i) ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_C,zero_add]
  exact h i

theorem combine (e : Module.Basis σ ℝ E) {P Q : σ → MvPolynomial σ ℝ} {t : ℝ}
    (pt : 0 < t) (x : E) :
    applyPoly e P x + t • applyPoly e (diff t P Q) x = applyPoly e Q x := by
  apply e.equivFun.injective
  unfold applyPoly
  rw [map_add,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,diff,map_mul,eval_C,map_sub]
  rw [←mul_assoc,mul_inv_cancel₀ pt.ne',one_mul,add_sub_cancel]
end Scope
end CutOverlaps.Lorentz
end
