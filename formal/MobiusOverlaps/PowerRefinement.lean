import MobiusOverlaps.Refinement

/-! Sharp bounds for positive masses split among at most N maps.
The endpoint r = 0 includes the ordinary scale sums. -/

noncomputable section
open Real
namespace MobiusOverlaps.Small

variable {X : Type*} {F : Finset X} {p : X → ℝ} {N : ℕ}

theorem rpow_tangent {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    a^r ≤ b^r * ((1-r) + r*(a/b)) := by
  have ht : -1 ≤ a/b - 1 := by linarith [div_pos ha hb]
  have h := rpow_one_add_le_one_add_mul_self ht hr hr'
  rw [show 1+(a/b-1) = a/b by ring,show 1+r*(a/b-1) = (1-r)+r*(a/b) by ring,
    div_rpow ha.le hb.le,div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (mul_comm _ _)

theorem power_refine (ne : F.Nonempty) (hp : ∀ x ∈ F, 0 < p x) (size : F.card ≤ N)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∑ x ∈ F, p x)^r ≤ ∑ x ∈ F, (p x)^r ∧
    ∑ x ∈ F, (p x)^r ≤ (N:ℝ)^(1-r) * (∑ x ∈ F, p x)^r := by
  let s := ∑ x ∈ F, p x
  have hs : 0 < s := Finset.sum_pos hp ne
  have hn : 0 < (N:ℝ) := by exact_mod_cast (Finset.card_pos.mpr ne).trans_le size
  constructor
  · calc
      _ = ∑ x ∈ F, s^(r-1)*p x := by
        rw [←Finset.mul_sum,rpow_sub_one hs.ne',div_mul_cancel₀ _ hs.ne']
      _ ≤ _ := by
        refine Finset.sum_le_sum fun x h => ?_
        have ha := hp x h
        have hx : p x ≤ s := Finset.single_le_sum (f := p) (fun z hz => (hp z hz).le) h
        have b := mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_nonpos ha hx (sub_nonpos.mpr hr')) ha.le
        rwa [rpow_sub_one ha.ne',div_mul_cancel₀ _ ha.ne'] at b
  have mean : 0 < s/N := by positivity
  have h : (∑ x ∈ F, ((1-r)+r*(p x/(s/N)))) ≤ (N:ℝ) := by
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,
      ←Finset.sum_div,show s/(s/N) = (N:ℝ) by field_simp]
    nlinarith [show (F.card : ℝ) ≤ N by exact_mod_cast size]
  calc
    _ ≤ ∑ x ∈ F, (s/N)^r * ((1-r)+r*(p x/(s/N))) :=
      Finset.sum_le_sum fun x hx => rpow_tangent (hp x hx) mean hr hr'
    _ ≤ (s/N)^r * N := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [div_rpow hs.le hn.le,rpow_sub hn,rpow_one]
      change s^r/(N:ℝ)^r*N = (N:ℝ)/(N:ℝ)^r*s^r
      ring

end MobiusOverlaps.Small
