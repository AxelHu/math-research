import FibreEntropy.Polynomials

/-!
# Projected recurrences force the projected residue to vanish

The displayed denominator only clears the residue. No minimality of that
denominator is assumed. The irreducibility of the selected factor supplies
the nonsingular head on the first axis, and the heat identity transfers it.
-/

open Polynomial Real TwoStrips
open scoped Polynomial

namespace FibreEntropy
noncomputable section

variable {a D L : ℕ} {p : ℤ[X]} {T z : ℝ} {U V : ℤ} {Z : GridValues}

theorem smaller_factor_unit (hp : Irreducible p) {g : ℤ[X]} (hd : g.natDegree < p.natDegree)
    (hg : g ∣ p) : IsUnit g := by
  obtain ⟨q, hq⟩ := hg
  rcases hp.isUnit_or_isUnit hq with h|h
  · exact h
  · have hh : g*q ≠ 0 := hq ▸ hp.ne_zero
    rw [hq, natDegree_mul (left_ne_zero_of_mul hh) h.ne_zero,
      natDegree_eq_zero_of_isUnit h, Nat.add_zero] at hd
    exact False.elim (lt_irrefl _ hd)

theorem primitive_factor (hp : Irreducible p) (hr : 0 < p.natDegree) :
    p.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro c h
  have hu := smaller_factor_unit hp (by rwa [natDegree_C]) h
  exact isUnit_C.mp hu

theorem unit_residue (h : IsUnit p) (hi : IntegralReal (((p.eval U : ℤ) : ℝ)*z)) :
    IntegralReal z := by
  obtain ⟨m, hm, rfl⟩ := Polynomial.isUnit_iff.mp h
  rw [eval_C] at hi
  rcases Int.isUnit_iff.mp hm with rfl|rfl
  · simpa using hi
  · obtain ⟨n,hn⟩ := hi
    refine ⟨-n, ?_⟩
    simp at hn ⊢
    linarith

theorem long_enough (ha : 2 ≤ a) (hT : 1 ≤ T) (hD : 0 < D)
    (hp : p ≠ 0) (hW : weight a p ≤ 8*scale a*T)
    (hL : L = axisLength T (log D / weight a p)) :
    0 < L ∧ p.natDegree+p.natDegree ≤ L := by
  have hA := scale_ge_one ha
  have hw := cost_nonneg ha hp
  have hlog : 0 ≤ log D := Real.log_nonneg (by exact_mod_cast hD)
  have hR := div_nonneg hlog hw
  have h₀ : 10000000*(T + log D / weight a p) ≤ (L : ℝ) := by
    rw [hL]
    exact Nat.le_ceil _
  have h₁ := degree_cost a hp
  have h₂ : (p.natDegree : ℝ) ≤ 8*T := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < scale a)
    linarith
  have h₃ : 0 < (L : ℝ) ∧ (p.natDegree : ℝ) + p.natDegree ≤ L := by
    constructor <;> linarith
  exact_mod_cast h₃

theorem window_contradiction {q : ℤ[X]} {r k : ℕ}
    (ha : 2 ≤ a) (hT : 1 ≤ T) (hD : 0 < D)
    (hp : p.IsPrimitive) (hq : q.IsPrimitive)
    (hr : 0 < r) (hdeg : p.natDegree = r) (hrel : Related a p q)
    (hzero : p.eval 0 ≠ 0) (hone : a = 2 → p.eval 1 ≠ 0)
    (hW : weight a p ≤ 8*scale a*T)
    (hL : axisLength T (log D / weight a p) + 1 = r+r+k)
    (h₁ : Axis r k D p) (h₂ : Axis r k D q) : False := by
  let w := weight a p
  let t := T*w + log D
  have hA := scale_ge_one ha
  have hlog : 0 ≤ log D := Real.log_nonneg (by exact_mod_cast hD)
  have hrw : (r : ℝ)*scale a ≤ w := by rw [← hdeg]; exact weight_ge_degree hp
  have hw : scale a ≤ w :=
    (le_mul_of_one_le_left (by linarith) (by exact_mod_cast hr : (1 : ℝ) ≤ r)).trans hrw
  have hw₀ : 0 < w := by linarith
  have htw : w ≤ T*w := le_mul_of_one_le_left hw₀.le hT
  have ht : scale a ≤ t := by unfold t; linarith
  have hl : log D ≤ t := by unfold t; linarith
  have hcost : w^2 ≤ 64*t*scale a := by
    have h := mul_le_mul_of_nonneg_right (show w ≤ 8*scale a*T from hW) hw₀.le
    unfold t
    nlinarith [mul_nonneg (by linarith : 0 ≤ scale a) hlog,
      mul_nonneg (by linarith : 0 ≤ scale a) (by linarith : 0 ≤ T*w)]
  have he : axisLength T (log D / w) = windowLength t w := by
    unfold axisLength windowLength t
    congr 1
    field_simp
  rw [← show w = weight a p from rfl, he] at hL
  obtain ⟨hlow, hhigh⟩ := (window_geometry hr hA ht hrw hcost).2 k hL
  have h := two_axis_log_bound ha hr hD hp hq hdeg hrel hzero hone h₁ h₂
  change (k : ℝ) * w ≤ _ at h
  linarith

theorem projected_residue (ha : 2 ≤ a) (hT : 1 ≤ T) (hD : 0 < D)
    (hUV : (a : ℤ)*U = 1+V) (hp : Irreducible p)
    (hzero : p.eval 0 ≠ 0) (hone : a = 2 → p.eval 1 ≠ 0)
    (hW : weight a p ≤ 8*scale a*T)
    (hL : L = axisLength T (log D / weight a p))
    (hl : Lifts U V z Z) (hd : IntegralReal ((D : ℝ)*z))
    (hpz : IntegralReal (((p.eval U : ℤ) : ℝ)*z))
    (h₁b : ∀ i < L, |Z i 0| ≤ exp (-6*weight a p))
    (h₂b : ∀ i < L, |Z 0 i| ≤ exp (-6*weight a p))
    (hh : ∀ i j, i+j+1 < p.natDegree+p.natDegree → Heat a Z i j) :
    IntegralReal z := by
  by_contra hnot
  have h₁ : Represents U z (fun i => Z i 0) := by
    intro i
    simpa using hl i 0
  have h₂ : Represents V z (fun j => Z 0 j) := by
    intro j
    simpa using hl 0 j
  let r := p.natDegree
  let k := L+1-(r+r)
  obtain ⟨hL₀, hLr⟩ := long_enough ha hT hD hp.ne_zero hW hL
  have hk : 0 < k := by unfold k r; omega
  have he : L+1 = r+r+k := by unfold k r; omega
  have hw : 0 < weight a p := by linarith [(factor_cost ha hp U).1]
  have hb₁ : ∀ i < r+r+k-1, |Z i 0| ≤ exp (-6*weight a p) :=
    fun i hi => h₁b i (by omega)
  have hb₂ : ∀ i < r+r+k-1, |Z 0 i| ≤ exp (-6*weight a p) :=
    fun i hi => h₂b i (by omega)
  have hpz' : IntegralReal (((1 : ℤ) : ℝ) * ((p.eval U : ℤ) : ℝ)*z) := by simpa using hpz
  have hrec : Recurs r k (fun i => Z i 0) p.coeff :=
    h₁.recurrence hw le_rfl hb₁ (by decide : (1 : ℤ) ≠ 0) (basic_height ha hp.ne_zero) hpz'
  have hr : 0 < r := by
    by_contra! h
    have hr₀ : r = 0 := by omega
    have hh₀ := hrec 0 (by omega)
    simp only [hr₀, zero_add, Finset.range_one, Finset.sum_singleton] at hh₀
    have hcoeff : p.coeff 0 ≠ 0 := by
      intro hz
      have hep : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hr₀
      exact hp.ne_zero (hep.trans (by simp [hz]))
    have hz : Z 0 0 = 0 := (mul_eq_zero.mp hh₀).resolve_right (by exact_mod_cast hcoeff)
    obtain ⟨b,hb⟩ := h₁ 0
    simp only [hz, pow_zero, one_mul, zero_sub] at hb
    exact hnot ⟨-b, by rw [Int.cast_neg, ← hb, neg_neg]⟩
  have hprim := primitive_factor hp hr
  have hhead := h₁.horizontal_head hr hk hD hd hprim rfl hrec
    (fun _ _ hdeg hdiv hi => hnot (unit_residue (smaller_factor_unit hp hdeg hdiv) hi))
  have hv := vertical_head (by omega : 0 < a) hh hhead
  obtain ⟨s,q,hs,hq,hcomp⟩ := transformed_primitive (by omega : 0 < a) hp.ne_zero
  have hrel := hcomp.primitive_part (by omega) hs
  have hqd := related_degree (by omega) hprim hrel
  have hmass := common_height ha hprim rfl hcomp
  apply window_contradiction ha hT hD hprim hq hr rfl hrel hzero hone hW
    (k := k) (hL ▸ he)
  · exact h₁.axis hw le_rfl hd hb₁ (by decide : (1 : ℤ) ≠ 0) hmass.1 hpz' hhead
  · exact h₂.axis hw hqd.le hd hb₂ hs hmass.2 (hcomp.integral hUV hpz) hv

end
end FibreEntropy
