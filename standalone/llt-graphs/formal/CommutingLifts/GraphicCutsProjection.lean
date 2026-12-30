module
public import CommutingLifts.GraphicCutsGrid

/-!
# The concurrent difference lines of a projected six-plane arrangement
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Grid

variable {K : Type*} [Field K]

/-- Normalize the third coefficient of each line to one. -/
def chart (x y : Fin 3 → K) : Fin 3 → Triple K := fun i => ⟨x i, y i, 1⟩

theorem swap_products {x y : Fin 3 → K} {i j k : Fin 3} (hn : y k ≠ 0)
    (h : triangle (chart x y) i j k) (g : triangle (chart x y) j i k) :
    x i*y i = x j*y j := by
  simp only [triple_eq,chart,one_mul,mul_one] at h g
  apply mul_right_cancel₀ hn
  linear_combination y i * g - y j * h

theorem constant_fiber {u v w : K} {x y : Fin 3 → K}
    (f : ∀ i, u*x i + v*y i + w = 0) {i j : Fin 3} (hne : x i ≠ x j)
    (e : x i*y i = x j*y j) : u*(x i+x j)+w = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination x i * f i - x j * f j - v * e

theorem chart_missing {u v w : K} {x y : Fin 3 → K}
    (f : ∀ i, u*x i + v*y i + w = 0) (hu : u ≠ 0)
    (hx : Function.Injective x) (hy : ∀ i, y i ≠ 0) :
    ¬ All (triangle (chart x y)) := by
  rintro ⟨⟨a,_,c⟩,⟨d,_,f'⟩⟩
  have e := constant_fiber f (hx.ne (show (0:Fin 3) ≠ 1 by decide)) (swap_products (hy 2) a d)
  have g := constant_fiber f (hx.ne (show (2:Fin 3) ≠ 0 by decide)) (swap_products (hy 1) c f')
  have t : u*x 1 = u*x 2 := by linear_combination e - g
  exact (show (1:Fin 3) ≠ 2 by decide) (hx (mul_left_cancel₀ hu t))

theorem chart_positive {u v w : K} {x y : Fin 3 → K}
    (f : ∀ i, u*x i + v*y i + w = 0) (hu : u ≠ 0)
    (hx : Function.Injective x) (nx : ∀ i, x i ≠ 0) (ny : ∀ i, y i ≠ 0) :
    6 + more (triangle (chart x y)) < 8 + (2 + parts (triangle (chart x y))) :=
  triangle_positive _ (fun i => ⟨nx i,ny i,one_ne_zero⟩) (chart_missing f hu hx ny)

def diff (a b : Triple K) : Triple K := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩

def meet (a b : Triple K) : Triple K :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

theorem concur (a b c : Triple K) :
    let p := meet (diff a b) (diff b c)
    incidence (diff a b) p = 0 ∧ incidence (diff b c) p = 0 ∧ incidence (diff c a) p = 0 := by
  simp only [meet, incidence, diff]
  exact ⟨by ring,by ring,by ring⟩

theorem projects (a b z : Triple K) :
    (∃ w : K, w + incidence a z = 0 ∧ w + incidence b z = 0) ↔ incidence (diff a b) z = 0 := by
  simp only [diff,incidence]
  constructor
  · rintro ⟨w,h,g⟩
    linear_combination h-g
  · intro h
    refine ⟨-(a.x*z.x+a.y*z.y+a.z*z.z),neg_add_cancel _,?_⟩
    linear_combination -h

theorem projected_positive (l : Fin 3 → Triple K) (p : Triple K)
    (hp : p.x ≠ 0) (inc : ∀ i, incidence (l i) p = 0)
    (nz : ∀ i, (l i).x ≠ 0 ∧ (l i).y ≠ 0 ∧ (l i).z ≠ 0)
    (sep : ∀ i j, i ≠ j → (meet (l i) (l j)).y ≠ 0) :
    let x := fun i => (l i).x / (l i).z
    let y := fun i => (l i).y / (l i).z
    6 + more (triangle (chart x y)) < 8 + (2 + parts (triangle (chart x y))) := by
  dsimp only
  apply chart_positive (v := p.y) (w := p.z) _ hp
  · intro i j h
    by_contra hn
    have g := (div_eq_div_iff (nz i).2.2 (nz j).2.2).mp h
    apply sep i j hn
    simp only [meet]
    linear_combination -g
  · exact fun i => div_ne_zero (nz i).1 (nz i).2.2
  · exact fun i => div_ne_zero (nz i).2.1 (nz i).2.2
  · intro i
    have e := inc i
    unfold incidence at e
    apply mul_right_cancel₀ (nz i).2.2
    simp only [add_mul,mul_assoc,div_mul_cancel₀ _ (nz i).2.2]
    linear_combination e

/-- The two forbidden sizes after taking restrictions and deletions. -/
theorem thresholds (d m : ℕ) :
    (d ≤ 2 ∨ m ≤ d+1 ∨ (d = 3 ∧ m = 5)) ↔
    ¬((3 ≤ d ∧ 3 ≤ m-d) ∨ (4 ≤ d ∧ 2 ≤ m-d)) := by omega

end Grid

end GraphicCuts

end
end CommutingLifts
