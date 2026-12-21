import ReflectedPins.Spread

/-! The two-measure weak inequality with the exact leading constant, for every discrete threshold x. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

variable {d x : ℝ}

def bill (b u : ℕ) :=
  ∑ j ∈ range (u+1), R.markers b j * max (R.α (u-j)-R.c b u) 0

def poor (b : ℕ) (T : ℝ) := (range b).filter (fun u => T < R.bill b u)

def fails (u : ℕ) (T x : ℝ) :=
  R.S.filter (fun b => u < b ∧ R.bill b u ≤ T ∧ x < q-R.c b u)

theorem bad_count (hi : R.Integral) (hb : b ∈ R.S) (hT : 0 < T) :
    ((R.poor b T).card:ℝ) ≤ 2*E*n/T := by
  have hb' : (b:ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_succ_le (R.support_limit hb))
  exact ((R.horizon hi hb).poor_count hT).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb' (by linarith only [R.pos])) hT.le)

theorem subset_range : R.S ⊆ range n :=
  fun _ hb => mem_range.mpr (R.support_limit hb)

theorem few (hp : 0 ≤ rate p q) (hi : R.Integral)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hx : 0 < x) (u : ℕ) :
    ((R.fails u T x).card:ℝ)*(x*(u+1:ℕ)) ≤
      ((u+1:ℕ):ℝ)*R.top n+n*reserve A n p K E T ε := by
  let W := reserve A n p K E T ε
  have hh : R.fails u T x ⊆ R.S := filter_subset _ _
  have ht : ∀ b ∈ R.fails u T x, Starved R.S (R.smoothPrice u x W) b := by
    intro b hb
    obtain ⟨hb,hu,hb',hs⟩ := mem_filter.mp hb
    exact R.starved hx hu (Nat.le_of_succ_le (R.support_limit hb))
      (R.low_window hp hi A hK hε hT hb hu hb' hx hs)
  have hn := reserve_pos A R.pos.le hT.le hε.le n p K
  have hs := starved_count hh (hh.trans R.subset_range) (fun i _ =>
    R.smoothPrice_nn hx hn u i) ht
  apply (le_div_iff₀ (by positivity : 0 < x*(u+1:ℕ))).mp
  apply hs.trans
  unfold smoothPrice
  simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add (R.spread_sum u) le_rfl)
    (inv_nonneg.mpr (by positivity))

theorem usable (hp : 0 ≤ rate p q) (hi : R.Integral)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hx : 0 < x) {w : ℝ} (hw : reserve A n p K E T ε ≤ w*(u+1:ℕ)) :
    ((R.fails u T x).card:ℝ)*x ≤ R.top n+n*w := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((u+1:ℕ):ℝ))
  linarith only [R.few hp hi A hK hε hT hx u,
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) n)]

end Rows

end ReflectedPins
