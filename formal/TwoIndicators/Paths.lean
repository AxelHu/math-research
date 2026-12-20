import TwoIndicators.Norm

/-!
Equations (7)–(13) of the paper, in the normalization D ≤ 1.
A and B are the scaled exclusive masses. U and V are the two
scaled contributions of the common part. A positive overlap is
required here. The separate zero-overlap bound is below.
-/
noncomputable section
namespace TwoIndicators

variable {p q c d A B U V R S : ℝ}

structure Feasible (q A B U V : ℝ) : Prop where
  left : 0 ≤ A
  right : 0 ≤ B
  first : 0 < U
  second : 0 < V
  order₁ : (A + U) ^ q + B ^ q ≤ 1
  order₂ : A ^ q + (B + V) ^ q ≤ 1

def mixture (p c d A B U V : ℝ) : ℝ :=
  c * A + d * B + gauge p (c * U) (d * V)

def profile (p c d R S : ℝ) : ℝ :=
  gauge p (c * R) (d * (1 - S)) + gauge p (c * (1 - R)) (d * S)

/-- The positive common masses impose no extra compatibility
condition once both heights may vary. -/
theorem realize (hp : 0 < p) (f : Feasible q A B U V) :
    ∃ x y h k : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 < h ∧ 0 < k ∧
      A = h ^ p⁻¹ * x ∧ B = k ^ p⁻¹ * y ∧ U = h ^ p⁻¹ ∧ V = k ^ p⁻¹ := by
  refine ⟨A / U, B / V, U ^ p, V ^ p, div_nonneg f.left f.first.le,
    div_nonneg f.right f.second.le, Real.rpow_pos_of_pos f.first _,
    Real.rpow_pos_of_pos f.second _, ?_⟩
  rw [Real.rpow_rpow_inv f.first.le hp.ne', Real.rpow_rpow_inv f.second.le hp.ne',
    mul_div_cancel₀ _ f.first.ne', mul_div_cancel₀ _ f.second.ne']
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem disjoint_bound (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : A ^ q + B ^ q ≤ 1) :
    c * A + d * B ≤ 1 := by
  simpa only [w.gauge_eq] using two_holder_unit hpq w.1.le w.2.1.le ha hb h

theorem linear_split (c d A B U V R S : ℝ) :
    c * A + d * B + (c * U * R + d * V * S) =
       (c * R * (A + U) + d * (1-S) * B) + (c * (1-R) * A + d * S * (B+V)) := by
  ring

theorem linear_bound (hpq : p.HolderConjugate q) (w : Arc p c d)
    (f : Feasible q A B U V) (h : Arc q R S) :
    c * A + d * B + (c * U * R + d * V * S) ≤ profile p c d R S := by
  rw [linear_split, profile]
  exact add_le_add
    (two_holder_unit hpq (mul_pos w.1 h.1).le
      (mul_pos w.2.1 (sub_pos.mpr (h.swap.left_lt hpq.symm.lt))).le
      (add_nonneg f.left f.first.le) f.right f.order₁)
    (two_holder_unit hpq (mul_pos w.1 (sub_pos.mpr (h.left_lt hpq.symm.lt))).le
      (mul_pos w.2.1 h.2.1).le f.left (add_nonneg f.right f.second.le) f.order₂)

/-- An arbitrary positive-overlap model is bounded by the profile
at the weight of its first label in the intersection. -/
theorem mixture_le_profile (hpq : p.HolderConjugate q) (w : Arc p c d)
    (f : Feasible q A B U V) :
    ∃ R S : ℝ, Arc q R S ∧
      R ^ q = (c * U) ^ p / ((c * U) ^ p + (d * V) ^ p) ∧
      mixture p c d A B U V ≤ profile p c d R S := by
  have hu := mul_pos w.1 f.first
  have hv := mul_pos w.2.1 f.second
  have h := face_arc hpq hu hv
  refine ⟨_, _, h, face_pow hpq hu hv, ?_⟩
  simpa only [face_support hpq hu hv, mixture] using linear_bound hpq w f h

theorem profile_le_mixture (hpq : p.HolderConjugate q) (w : Arc p c d) (h : Arc q R S) :
    ∃ A B U V : ℝ, Feasible q A B U V ∧
      (A + U) ^ q + B ^ q = 1 ∧ A ^ q + (B + V) ^ q = 1 ∧
      profile p c d R S ≤ mixture p c d A B U V := by
  have hx₁ := mul_pos w.1 h.1
  have hx₂ := mul_pos w.2.1 (sub_pos.mpr (h.swap.left_lt hpq.symm.lt))
  have hy₁ := mul_pos w.1 (sub_pos.mpr (h.left_lt hpq.symm.lt))
  have hy₂ := mul_pos w.2.1 h.2.1
  have hx := face_arc hpq hx₁ hx₂
  have hy := face_arc hpq hy₁ hy₂
  have hr : d * (1-S) / (c*R) < d * S / (c*(1-R)) := by
    rw [div_lt_div_iff₀ hx₁ hy₁]
    have hall := mul_pos (mul_pos w.1 w.2.1) (sub_pos.mpr (h.sum_gt hpq.symm.lt))
    linarith only [hall]
  have ord := hx.ordered hy hpq.symm.pos (by
    rw [face_slope p hx₁ hx₂, face_slope p hy₁ hy₂]
    exact Real.rpow_lt_rpow (div_pos hx₂ hx₁).le hr hpq.sub_one_pos)
  let X := face p (c*R) (d*(1-S))
  let B := face p (d*(1-S)) (c*R)
  let A := face p (c*(1-R)) (d*S)
  let Y := face p (d*S) (c*(1-R))
  have hU : 0 < X-A := sub_pos.mpr ord.1
  have hV : 0 < Y-B := sub_pos.mpr ord.2
  have e₁ : (A+(X-A)) ^ q + B ^ q = 1 := by rw [show A+(X-A)=X by ring]; exact hx.2.2
  have e₂ : A ^ q + (B+(Y-B)) ^ q = 1 := by rw [show B+(Y-B)=Y by ring]; exact hy.2.2
  refine ⟨A,B,X-A,Y-B,⟨hy.1.le,hx.2.1.le,hU,hV,e₁.le,e₂.le⟩,e₁,e₂,?_⟩
  apply le_trans _ (add_le_add_right
    (two_holder_unit hpq (mul_pos w.1 hU).le (mul_pos w.2.1 hV).le
      h.1.le h.2.1.le h.2.2.le) (c*A+d*B))
  rw [linear_split, show A+(X-A)=X by ring, show B+(Y-B)=Y by ring]
  exact le_of_eq (congrArg₂ (· + ·) (face_support hpq hx₁ hx₂).symm
    (face_support hpq hy₁ hy₂).symm)

/-- Equality of all upper bounds, without requiring compactness of the
original class of measure spaces or of the positive height ratios. -/
theorem exact_profile (hpq : p.HolderConjugate q) (w : Arc p c d) (C : ℝ) :
    (∀ A B U V, Feasible q A B U V → mixture p c d A B U V ≤ C) ↔
      (∀ R S, Arc q R S → profile p c d R S ≤ C) := by
  constructor
  · intro hall R S h
    obtain ⟨A,B,U,V,f,_,_,hle⟩ := profile_le_mixture hpq w h
    exact hle.trans (hall A B U V f)
  · intro hall A B U V f
    obtain ⟨R,S,h,_,hle⟩ := mixture_le_profile hpq w f
    exact hle.trans (hall R S h)

end TwoIndicators
