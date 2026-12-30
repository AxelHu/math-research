module

public import OrderedTranslation.Filtration
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
# Leading terms in polynomial units

The variable X is central even when the coefficient ring is
noncommutative. Units congruent to 1 modulo X^d form a subgroup,
and commutators have the usual leading matrix bracket.
-/

namespace OrderedPhases.PolynomialUnits

open Polynomial
open scoped commutatorElement

variable {R : Type*} [Ring R] {d e : ℕ} {g h : R[X]ˣ} {a b : R}

def Term (d : ℕ) (g : R[X]ˣ) (a : R) : Prop :=
  ∃ u : R[X], g.val = 1 + X^d * u ∧ constantCoeff u = a

theorem Term.constant (hg : Term d g a) (hd : 0 < d) : constantCoeff g.val = 1 := by
  obtain ⟨u,hu,_⟩ := hg
  rw [hu,map_add,map_one,map_mul,map_pow,show constantCoeff (X : R[X]) = 0 by simp,
    zero_pow hd.ne',zero_mul,add_zero]

theorem Term.inverse (hg : Term d g a) (hd : 0 < d) : Term d g⁻¹ (-a) := by
  have he : constantCoeff (g⁻¹).val = 1 := by
    have h := congrArg constantCoeff g.val_inv
    rwa [map_mul,hg.constant hd,one_mul,map_one] at h
  obtain ⟨u,hu,ha⟩ := hg
  refine ⟨-(u*(g⁻¹).val),?_,by rw [map_neg,map_mul,ha,he,mul_one]⟩
  have h := g.val_inv
  change g.val * (g⁻¹).val = 1 at h
  rw [hu,add_mul,one_mul,mul_assoc] at h
  rw [mul_neg,← h,add_neg_cancel_right]

theorem Term.product (hg : Term d g a) (hh : Term d h b) (hd : 0 < d) :
    Term d (g*h) (a+b) := by
  have he := hh.constant hd
  obtain ⟨u,hu,ha⟩ := hg
  obtain ⟨v,hv,hb⟩ := hh
  refine ⟨u*h.val + v,?_,by rw [map_add,map_mul,he,mul_one,ha,hb]⟩
  change g.val * h.val = _
  rw [hu,add_mul,one_mul,mul_assoc,mul_add,hv]
  abel

private theorem cross (u v : R[X]) (d e : ℕ) :
    (X^d * u) * (X^e * v) = X^(d+e) * (u*v) := by
  rw [← mul_assoc, mul_assoc (X^d),← X_pow_mul,← mul_assoc,← pow_add,mul_assoc]

theorem Term.bracket (hg : Term d g a) (hh : Term e h b) (hd : 0 < d) (he : 0 < e) :
    Term (d+e) ⁅g,h⁆ (a*b - b*a) := by
  have hi := (hg.inverse hd).constant hd
  have hj := (hh.inverse he).constant he
  obtain ⟨u,hu,ha⟩ := hg
  obtain ⟨v,hv,hb⟩ := hh
  have hm : g.val * h.val - h.val * g.val = X^(d+e) * (u*v - v*u) := by
    rw [hu,hv,add_mul,add_mul,one_mul,one_mul,mul_add,mul_add,
      mul_one,mul_one,cross,cross,Nat.add_comm e d,mul_sub]
    abel
  refine ⟨(u*v-v*u)*(g⁻¹).val*(h⁻¹).val,?_,?_⟩
  · change g.val * h.val * (g⁻¹).val * (h⁻¹).val = _
    rw [← mul_assoc,← mul_assoc,← hm,sub_mul,sub_mul,
      mul_assoc h.val g.val,show g.val * (g⁻¹).val = 1 from g.val_inv,mul_one,
      show h.val * (h⁻¹).val = 1 from h.val_inv,add_sub_cancel]
  rw [map_mul,map_mul,map_sub,map_mul,map_mul,hi,hj,ha,hb,mul_one,mul_one]

theorem Term.nonzero (hg : Term d g a) (ha : a ≠ 0) (b : R) : ¬ Term (d+1) g b := by
  rintro ⟨v,hv,_⟩
  obtain ⟨u,hu,he⟩ := hg
  rw [hu,pow_succ,mul_assoc (X^d)] at hv
  have h := congrArg (fun w : R[X] => w.coeff (0+d)) (add_left_cancel hv)
  rw [coeff_X_pow_mul,coeff_X_pow_mul,coeff_X_mul_zero] at h
  exact ha (he.symm.trans h)

def congruence (R : Type*) [Ring R] (d : ℕ) (hd : 0 < d) : Subgroup R[X]ˣ where
  carrier := {g | ∃ a, Term d g a}
  one_mem' := ⟨0,0,by simp,by simp⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_,ha.product hb hd⟩
  inv_mem' := by
    rintro g ⟨a,ha⟩
    exact ⟨_,ha.inverse hd⟩

theorem lower_central {G : Type*} [Group G] (φ : G →* R[X]ˣ)
    (h : ∀ x, ∃ a, Term 1 (φ x) a) (r : ℕ) :
    lowerCentralSeries G r ≤ (congruence R (r+1) (by omega)).comap φ := by
  induction r with
  | zero => exact fun x _ => h x
  | succ r ih =>
    rw [central_step]
    apply Subgroup.commutator_le.mpr
    intro x _ y hy
    obtain ⟨a,ha⟩ := h x
    obtain ⟨b,hb⟩ := ih hy
    rw [Subgroup.mem_comap,map_commutatorElement]
    exact ⟨_,by simpa only [Nat.add_comm 1 (r+1)] using ha.bracket hb (by omega) (by omega)⟩

end OrderedPhases.PolynomialUnits
