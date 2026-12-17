import SidonPeaks.Evaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! A direct bound for the number of points of the new line that can
participate in old quotients. We use the two affine charts of the
space of lines instead of counting the whole projective plane. -/

namespace SidonPeaks

variable {E : Type*} [Field E] {K L : Subfield E}

/-- Value of the monic quadratic with coefficient pair (b,c). -/
def quad (z : E) (b c : K) : E := z^2 + b.val * z + c.val

/-- Vertical lines are encoded by one coefficient, others by slope and intercept. -/
def chord (β a : E) : (K ⊕ (K × K)) → E
  | .inl b => (β-a)*(β+a+b.val)
  | .inr (s,t) => (β-a)*(β*a+s.val*(β+a)-t.val)

/-- Every nonzero determinant is represented, up to a scalar, by a line. -/
theorem chord_normalize (β a : E) (b c d e : K)
    (ne : quad β b c * quad a d e - quad β d e * quad a b c ≠ 0) :
    ∃ l : K ⊕ (K × K), ∃ z : E, z ∈ K ∧ z ≠ 0 ∧
      quad β b c * quad a d e - quad β d e * quad a b c = z * chord β a l := by
  by_cases hb : d = b
  · subst d
    have he : e.val - c.val ≠ 0 := by
      intro he
      have this : e = c := Subtype.ext (sub_eq_zero.mp he)
      subst e
      exact ne (sub_self _)
    refine ⟨.inl b, e.val - c.val, K.sub_mem e.property c.property, he, ?_⟩
    unfold quad
    simp only [chord]
    ring
  · let s : K := (e-c)/(d-b)
    have hdb : d.val - b.val ≠ 0 := sub_ne_zero.mpr (fun h => hb (Subtype.ext h))
    refine ⟨.inr (s, c-s*b), d.val - b.val, K.sub_mem d.property b.property, hdb, ?_⟩
    have sl : s.val * (d.val - b.val) = e.val - c.val := div_mul_cancel₀ _ hdb
    simp only [quad, chord, Subfield.coe_sub, Subfield.coe_mul]
    linear_combination -(β-a)*(β+a+b.val)*sl

/-- Consequence of a collision with two distinct points of the new line.
The old label has evaluations P(β) = p and R(a) = w · tag. -/
theorem ban_point (hkl : K ≤ L) (a β u v tag w : E) (b c d e : K)
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v)
    (hp : quad β b c ∈ L) (hp0 : quad β b c ≠ 0)
    (hw : w ∈ L) (hw0 : w ≠ 0) (ht : tag ≠ 0) (ha : quad a d e = w * tag)
    (cross : (a+u)*(quad β d e * quad a b c) = (a+v)*(quad β b c * quad a d e)) :
    ∃ l : K ⊕ (K × K), ∃ b' : E, b' ∈ L ∧ b' ≠ 0 ∧ chord β a l ≠ 0 ∧
      (a+u)*chord β a l = b'*tag := by
  let D := quad β b c * quad a d e - quad β d e * quad a b c
  have he : (a+u)*D = ((u-v)*quad β b c*w)*tag := by
    unfold D
    linear_combination -cross + (u-v)*quad β b c*ha
  have dn : D ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv) hp0) hw0) ht he.symm
  obtain ⟨l,z,hz,hz0,eq⟩ := chord_normalize β a b c d e dn
  change D = _ at eq
  refine ⟨l, (u-v)*quad β b c*w/z,
    L.div_mem (L.mul_mem (L.mul_mem (L.sub_mem hu hv) hp) hw) (hkl hz),
    div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv) hp0) hw0) hz0, ?_, ?_⟩
  · intro h
    exact dn (by rw [eq,h,mul_zero])
  · rw [eq] at he
    rw [div_mul_eq_mul_div, eq_div_iff hz0]
    linear_combination he

/-- The forbidden old ratios exclude at most one new point for each
line and each projective tag, no matter how many actual pairs occur. -/
theorem deletion_bound [Fintype K] {I T : Type*} [Fintype I] [Fintype T]
    (a β : E) (ha : a ∉ L) (tag : T → E)
    (u : I → E) (hu : ∀ i, u i ∈ L) (inj : Function.Injective u)
    (bad : ∀ i, ∃ t : T, ∃ l : K ⊕ (K × K), ∃ b : E, b ∈ L ∧ b ≠ 0 ∧
      chord β a l ≠ 0 ∧ (a+u i)*chord β a l = b*tag t) :
    Fintype.card I ≤ Fintype.card T * (Fintype.card K + Fintype.card K ^ 2) := by
  choose t l b h using bad
  have hi : Function.Injective (fun i => (t i, l i)) := by
    intro i j he
    obtain ⟨ht,hl⟩ := Prod.mk.inj he
    have hi' := (h i).2.2.2
    rw [ht, hl] at hi'
    apply inj
    apply affine_unique L ha (hu i) (hu j) (L.div_mem (h i).1 (h j).1)
    rw [div_mul_eq_mul_div, eq_div_iff (h j).2.1]
    apply mul_right_cancel₀ (h j).2.2.1
    linear_combination b j * hi' - b i * (h j).2.2.2
  simpa only [Fintype.card_prod, Fintype.card_sum, sq] using Fintype.card_le_of_injective _ hi

/-- A raw bound from collisions, without projective classes in the hypotheses.
The t labels represent the classes of R(a); w is the scale factor. -/
theorem chord_exclusion {K L : Subfield E} (hkl : K ≤ L) [Fintype K]
    {I T : Type*} [Fintype I] [Fintype T] (a β : E) (ha : a ∉ L)
    (tag : T → E) (u : I → E) (hu : ∀ i, u i ∈ L) (inj : Function.Injective u)
    (bad : ∀ i, ∃ t : T, ∃ b c d e : K, ∃ v w : E, v ∈ L ∧ u i ≠ v ∧
      quad β b c ∈ L ∧ quad β b c ≠ 0 ∧ w ∈ L ∧ w ≠ 0 ∧ tag t ≠ 0 ∧
      quad a d e = w * tag t ∧
      (a+u i)*(quad β d e * quad a b c) = (a+v)*(quad β b c * quad a d e)) :
    Fintype.card I ≤ Fintype.card T * (Fintype.card K + Fintype.card K ^ 2) := by
  apply deletion_bound a β ha tag u hu inj
  intro i
  obtain ⟨t,b,c,d,e,v,w,hv,hne,hp,hp0,hw,hw0,ht,hq,he⟩ := bad i
  exact ⟨t, ban_point hkl a β (u i) v (tag t) w b c d e
    (hu i) hv hne hp hp0 hw hw0 ht hq he⟩

end SidonPeaks
