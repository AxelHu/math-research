import RotatingProducts.PivotCharts.ExteriorSize

/-! Comparison of exterior size profiles. The large-gap test can be
performed before finding coordinates, using three consecutive sizes. -/

noncomputable section

namespace PivotCharts

open RotatingProducts

variable {K : Type*} [NormedField K] {n : ℕ} {C D H : ℝ}
  {f g h : ℕ → ℝ} {X : Chart K n}

def Related (n : ℕ) (C : ℝ) (f g : ℕ → ℝ) : Prop :=
  ∀ l, l ≤ n → f l ≤ C * g l ∧ g l ≤ C * f l

theorem Related.symm (a : Related n C f g) : Related n C g f :=
  fun l hl => (a l hl).symm

theorem Related.trans (a : Related n C f g) (b : Related n D g h)
    (hc : 0 ≤ C) (hd : 0 ≤ D) : Related n (C * D) f h := by
  intro l hl
  constructor
  · rw [mul_assoc]
    exact (a l hl).1.trans (mul_le_mul_of_nonneg_left (b l hl).1 hc)
  · rw [mul_comm C D, mul_assoc]
    exact (b l hl).2.trans (mul_le_mul_of_nonneg_left (a l hl).2 hd)

theorem Related.raise (a : Related n C f g) (hfg : ∀ l, l ≤ n → 0 ≤ f l ∧ 0 ≤ g l)
    (hle : C ≤ D) : Related n D f g := by
  intro l hl
  exact ⟨(a l hl).1.trans (mul_le_mul_of_nonneg_right hle (hfg l hl).2),
    (a l hl).2.trans (mul_le_mul_of_nonneg_right hle (hfg l hl).1)⟩

/-- The large-gap test on the three exterior sizes around degree i+1. -/
def Cut (f : ℕ → ℝ) (C : ℝ) (i : ℕ) : Prop :=
  C * (f i * f (i+2)) < f (i+1) ^ 2

theorem mass_cut_of_gap (k : Fin n) (hk : k.val + 2 ≤ n)
    (hg : Gap X.scale D k) : Cut X.mass D k.val := by
  let j : Fin n := ⟨k.val+1, hk⟩
  have ha := hg j (by exact Nat.lt_succ_self _)
  have hb := mul_lt_mul_of_pos_right ha
    (mul_pos (X.mass_pos k.val) (X.mass_pos (k.val+1)))
  have he : X.mass (k.val+2) = X.scale j * X.mass (k.val+1) := X.mass_step j
  unfold Cut
  rw [he, pow_two]
  calc
    _ = D * X.scale j * (X.mass k.val * X.mass (k.val+1)) := by ring
    _ < X.scale k * (X.mass k.val * X.mass (k.val+1)) := hb
    _ = _ := by rw [← mul_assoc, ← X.mass_step]

theorem Cut.transfer {i : ℕ} (hi : i + 2 ≤ n)
    (hf : ∀ l, l ≤ n → 0 ≤ f l) (hg : ∀ l, l ≤ n → 0 ≤ g l)
    (hc : 0 ≤ C) (hh : 0 < H) (a : Related n H f g) (hd : C * H ^ 4 ≤ D)
    (cut : Cut f D i) : Cut g C i := by
  have hi₀ : i ≤ n := by omega
  have hi₁ : i+1 ≤ n := by omega
  have ht := mul_le_mul (a i hi₀).2 (a (i+2) hi).2 (hg _ hi)
    (mul_nonneg hh.le (hf _ hi₀))
  unfold Cut
  apply lt_of_mul_lt_mul_left _ (sq_nonneg H)
  calc
    _ ≤ H ^ 2 * (C * (H * f i * (H * f (i+2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hc) (sq_nonneg H)
    _ = C * H ^ 4 * (f i * f (i+2)) := by ring
    _ ≤ D * (f i * f (i+2)) :=
      mul_le_mul_of_nonneg_right hd (mul_nonneg (hf _ hi₀) (hf _ hi))
    _ < f (i+1) ^ 2 := cut
    _ ≤ (H * g (i+1)) ^ 2 := pow_le_pow_left₀ (hf _ hi₁) (a _ hi₁).1 _
    _ = _ := mul_pow _ _ _

end PivotCharts
