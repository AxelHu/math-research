import ObservedBands.Visible.Simultaneous
import ObservedBands.Exceptional

/-! Symmetric majorant for exceptional unit balls. The mass budget
is required for *all* translates, not only the central ball. -/

noncomputable section
namespace Visible
open Finset

variable {V I : Type*} [NormedAddCommGroup V]
  [Fintype I]

def hit (x y : V) : ℝ := if dist x y≤1 then 1 else 0
def hits (G : Finset V) (x : V) := ∑ y : G, (hit x y + hit (-x) y)
def majorant (G : Finset V) (δ : ℝ) (x : V) := 2*(δ+hits G x)

def UnitCap (w : I → ℝ) (ξ : I → V) (b : ℝ) : Prop :=
  ∀ i y, ∑ j, w j*hit (ξ i-ξ j) y ≤ b

theorem hit_nonneg (x y : V) : 0≤hit x y := by unfold hit; split <;> norm_num

theorem hit_reflect (x y : V) : hit (-x) y=hit x (-y) := by
  have h : dist (-x) y=dist x (-y) := by rw [←dist_neg_neg x (-y),neg_neg]
  rw [hit,hit,h]

theorem hits_nonneg (G : Finset V) (x : V) : 0≤hits G x :=
  sum_nonneg fun _ _ => add_nonneg (hit_nonneg _ _) (hit_nonneg _ _)

theorem majorant_symm (G : Finset V) (δ : ℝ) (x y : V) :
    majorant G δ (x-y) = majorant G δ (y-x) := by
  unfold majorant hits
  simp only [neg_sub]
  congr 2
  exact sum_congr rfl fun _ _ => add_comm _ _

theorem covers {G : Finset V} {x : V} (h : Covered G x) : 1≤hits G x := by
  obtain ⟨y,hy,hxy⟩ := h
  let z : G := ⟨y,hy⟩
  have hz : hit x z=1 := if_pos hxy
  have hu : 1≤hit x z+hit (-x) z := by
    rw [hz]
    exact le_add_of_nonneg_right (hit_nonneg _ _)
  exact hu.trans (single_le_sum (f:=fun j : G => hit x j+hit (-x) j)
    (fun j _ => add_nonneg (hit_nonneg _ _) (hit_nonneg _ _)) (mem_univ z))

theorem row_bound {w : I → ℝ} {ξ : I → V} {a b δ : ℝ}
    (G : Finset V) (hw : ∀ i, 0≤w i) (ha : ∑ i, w i≤a) (hd : 0≤δ)
    (hc : UnitCap w ξ b) (i : I) :
    ∑ j, w j*majorant G δ (ξ i-ξ j) ≤ 2*(a*δ+G.card*(2*b)) := by
  let E (y : G) (j : I) := hit (ξ i-ξ j) y+hit (-(ξ i-ξ j)) y
  have he (y : G) : ∑ j, w j*E y j ≤ 2*b := by
    simp only [E,hit_reflect,mul_add,sum_add_distrib,two_mul]
    exact add_le_add (hc i y) (hc i (-y))
  have h := ObservedBands.strips w (fun j => δ+hits G (ξ i-ξ j)) E
    hw hd (fun _ => le_rfl) ha he
  rw [Fintype.card_coe] at h
  unfold majorant
  simp_rw [mul_left_comm (w _) 2]
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end Visible
