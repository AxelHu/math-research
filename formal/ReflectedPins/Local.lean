import ReflectedPins.Union

/-! A single rank-level estimate on a regular interval. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j k a b l L : ℕ} {q E δ τ ρ : ℝ} (D : Band n p q E)

def density (a L : ℕ) := mean D.P a (3*L)
def level (a L i : ℕ) := mean (D.B i) a (3*L)
def angle (δ : ℝ) (L i : ℕ) := mean (D.Q δ i) 0 L
def strong (δ : ℝ) (L i : ℕ) : ℝ := if δ ≤ D.angle δ L i then 1 else 0

structure Local (a L : ℕ) (δ : ℝ) : Prop where
  wide : Wide E δ L
  fit : a+3*L ≤ n
  high : 8*δ ≤ D.density a L
  activity : ∀ t, a ≤ t → t+L ≤ a+3*L →
    |seg D.P t L - D.density a L*L| ≤ 2*δ^2*L
  levels : ∀ i < p, ∀ t, a ≤ t → t+L ≤ a+3*L →
    |seg (D.B i) t L - D.level a L i*L| ≤ 2*δ^2*L

theorem density_unit (a L : ℕ) : 0 ≤ D.density a L ∧ D.density a L ≤ 1 :=
  mean_unit D.activity _ _

theorem angle_scale (δ : ℝ) (hl : 0 < L) (i : ℕ) : D.angle δ L i * L = seg (D.Q δ i) 0 L :=
  mean_scale _ _ hl

namespace Local

variable {D} (T : D.Local a L δ)
include T

theorem good (hi : i < p) (h : δ ≤ D.angle δ L i) :
    D.density a L + (1-D.density a L)*D.angle δ L i ≤ D.level a L i + 8*δ := by
  have hl : L ≤ n := by have := T.fit; omega
  obtain ⟨t,ht,ht',hu,hw⟩ := find_contact T.wide D.activity (D.Q_unit δ i)
    (D.Q_change T.wide.pos hl i) (a:=a)
    (fun j hj => T.activity _ (by omega) (by omega))
  have hm := mul_le_mul T.high h (show 0 ≤ δ from T.wide.pos.le) (D.density_unit a L).1
  have hx := mul_le_mul_of_nonneg_right hm T.wide.length.le
  rw [←D.angle_scale _ (Nat.cast_pos.mp T.wide.length)] at hu hw
  have hc : 2*δ^2*L < contact D.P (D.Q δ i) L t := by
    linarith only [hu,hx,mul_pos (pow_pos T.wide.pos 2) T.wide.length]
  have he : t+2*L ≤ n := by have := T.fit; omega
  obtain ⟨k,hk,hp,hq,hb⟩ := D.corner T.wide he hc
  have hs := D.union_bound T.wide he hk hp hq hb
  rw [←D.angle_scale _ (Nat.cast_pos.mp T.wide.length)] at hs
  have h₁ := (abs_le.mp (T.activity t ht (by omega))).1
  have h₂ := (abs_le.mp (T.levels i hi (t+k) (by omega) (by omega))).2
  apply le_of_mul_le_mul_right _ T.wide.length
  linarith only [hs,h₁,h₂,hw,T.wide.shrink]

theorem level_lower (hi : i < p) :
    D.density a L*D.strong δ L i + (1-D.density a L)*D.angle δ L i ≤
      D.level a L i + 8*δ := by
  unfold strong
  split
  · rename_i he
    rw [mul_one]
    exact T.good hi he
  · rename_i he
    rw [mul_zero,zero_add]
    have h₁ := (mean_unit (D.B_unit i) a (3*L)).1
    have h₂ : 0 ≤ D.angle δ L i := (mean_unit (D.Q_unit δ i) _ _).1
    unfold level
    linarith only [h₁,mul_nonneg (D.density_unit a L).1 h₂,T.wide.pos,lt_of_not_ge he]

end Local
end Band

end Shear

end ReflectedPins
