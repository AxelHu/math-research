import ReflectedPins.Reserve

/-! An actual low integer column forces a strictly underpopulated interval ending at the reflection centre. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

variable {d W x : ℝ}

theorem prefix_cap (hp : 0 ≤ rate p q) (hi : R.Integral)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hb : b ∈ R.S) (hu : u < b) (ht : (R.horizon hi hb).line u ≤ T)
    (hd : d ≤ δ) (hs : R.Lower b u δ) :
    δ*(q-R.c b u)*((u+1:ℕ):ℝ) ≤ R.top b-R.top (b-radius u)+
      reserve A n p K E T ε := by
  have hh : δ ≤ 1 := by
    have he := hs 1 (by decide) (radius_pos u)
    have hv : UnitData (flag R.S) := by intro i; unfold flag;split <;> norm_num
    have hw := he.trans (seg_unit hv (b+1-1) 1)
    simpa only [Nat.cast_one,mul_one] using hw
  have hx := A.density_pos.trans_le hd
  have he : δ*(q-R.c b u)*((u+1:ℕ):ℝ) ≤ R.delta b (u+1)+debt A b p K E T ε :=
    (R.horizon hi hb).lower_deficit (A.reuse hd hx.le) hx.le hh hK hε hT hu ht
      (R.prefix_lower hi hb hu hs)
  have hf := R.delta_paid hp hb (show u+1 ≤ b by omega)
    ((radius_small u).trans hu) (radius_cover u)
  have hh' := debt_mono A R.pos.le hT.le hε.le (Nat.le_of_succ_le (R.support_limit hb)) p K
  unfold reserve
  linarith only [he,hf,hh',mul_nonneg (mul_nonneg A.density_pos.le
    (Nat.cast_nonneg (α:=ℝ) p)) (Nat.cast_nonneg (α:=ℝ) n)]

def cutPrice (b u : ℕ) (x W : ℝ) :=
  (R.top b-R.top (b-radius u)+W)/(x*(u+1:ℕ))

theorem low_window (hp : 0 ≤ rate p q) (hi : R.Integral)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hb : b ∈ R.S) (hu : u < b) (ht : (R.horizon hi hb).line u ≤ T)
    (hx : 0 < x) (hc : x < q-R.c b u) :
    ¬R.Lower b u (R.cutPrice b u x (reserve A n p K E T ε)) := by
  let W := reserve A n p K E T ε
  have hl : 0 < ((u+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hd : d ≤ R.cutPrice b u x W := by
    have hh : x ≤ (p:ℝ) :=
      hc.le.trans ((sub_le_self _ (R.nonneg _)).trans R.qle)
    have ht' : u+1 ≤ n := hu.trans_le (Nat.le_of_succ_le (R.support_limit hb))
    have hv := mul_le_mul hh (Nat.cast_le.mpr ht') hl.le (Nat.cast_nonneg _)
    unfold cutPrice W reserve
    apply (le_div_iff₀ (mul_pos hx hl)).mpr
    linarith only [mul_le_mul_of_nonneg_left hv A.density_pos.le,R.pos,
      debt_pos A R.pos.le hT.le hε.le n p K,R.rising (Nat.sub_le b (radius u))]
  intro hs
  have hh := R.prefix_cap hp hi A hK hε hT hb hu ht hd hs
  have hw : R.cutPrice b u x W*(x*((u+1:ℕ):ℝ)) =
      R.top b-R.top (b-radius u)+W := div_mul_cancel₀ _ (mul_pos hx hl).ne'
  have hz := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hc hl)
    (A.density_pos.trans_le hd)
  rw [mul_assoc] at hh
  exact hz.not_ge (hh.trans hw.ge)

end Rows

end ReflectedPins
