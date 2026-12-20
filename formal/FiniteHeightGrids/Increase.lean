import FiniteHeightGrids.Norm
import FiniteHeightGrids.Stability

/-!
Strict increase of the mixture objective under a simultaneous split.
Any row where two positive columns use different relative perturbations
already gives a strict gain.
-/

noncomputable section
namespace FiniteHeightGrids

open Filter Topology

variable {R I : Type*} [Fintype R] [Fintype I]
variable {a b : R → I → ℝ} {p q C t : ℝ} {w : I → ℝ}

def objective (p : ℝ) (w : I → ℝ) (a : R → I → ℝ) :=
  ∑ r, root p w (a r)

theorem scale_pos (ht : 0 < t) (ht' : t < 1) {v : ℝ} (hv : v ∈ Set.Icc (-1:ℝ) 1)
    (z : Bool) : 0 < scale t v z := by
  have h₁ := mul_le_mul_of_nonneg_left hv.1 ht.le
  have h₂ := mul_le_mul_of_nonneg_left hv.2 ht.le
  cases z <;> simp only [scale,Bool.false_eq_true,if_false,if_true] <;> linarith

omit [Fintype I] [Fintype R] in
theorem halves_add (a b : R → I → ℝ) (t : ℝ) (r : R) :
    halves a b t (r,true) + halves a b t (r,false) = a r := by
  ext i
  exact scale_sum t (b r i) (a r i)

omit [Fintype I] [Fintype R] in
theorem halves_directions {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (ht : 0 < t) {r : R} {i j : I} (hi : 0 < a r i) (hj : 0 < a r j)
    (hne : b r i ≠ b r j) :
    divide (halves a b t (r,true)) s ≠ divide (halves a b t (r,false)) u := by
  intro he
  have he' (k : I) : halves a b t (r,true) k * u = halves a b t (r,false) k * s :=
    (div_eq_div_iff hs.ne' hu.ne').mp (congrFun he k)
  have hz : (halves a b t (r,true) i * halves a b t (r,false) j -
      halves a b t (r,true) j * halves a b t (r,false) i) * u = 0 := by
    rw [sub_mul,mul_right_comm _ _ u,he' i,mul_right_comm (halves a b t (r,true) j) _ u,he' j]
    ring
  have heq : halves a b t (r,true) i * halves a b t (r,false) j -
      halves a b t (r,true) j * halves a b t (r,false) i =
      t*(b r i-b r j)*a r i*a r j/2 := by
    simp only [halves,scale,if_true,if_false,Bool.false_eq_true]
    ring
  rw [heq] at hz
  have h₀ := sub_ne_zero.mpr hne
  exact (mul_ne_zero (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ht.ne' h₀) hi.ne') hj.ne') two_ne_zero) hu.ne') hz

theorem split_gain (hp : 1 < p) (hw : ∀ i, 0 < w i)
    (ha : ∀ r i, 0 ≤ a r i) (hl : ∀ r, ∃ i, 0 < a r i)
    (hb : ∀ r i, b r i ∈ Set.Icc (-1:ℝ) 1)
    (hm : ∃ r i j, 0 < a r i ∧ 0 < a r j ∧ b r i ≠ b r j)
    (ht : 0 < t) (ht' : t < 1) :
    objective p w a < objective p w (halves a b t) := by
  have h (r : R) (z : Bool) (i : I) : 0 ≤ halves a b t (r,z) i :=
    mul_nonneg (scale_pos ht ht' (hb r i) z).le (ha r i)
  have h' (r : R) (z : Bool) : ∃ i, 0 < halves a b t (r,z) i := by
    obtain ⟨i,hi⟩ := hl r
    exact ⟨i,mul_pos (scale_pos ht ht' (hb r i) z) hi⟩
  have hr (r : R) := root_triangle hp hw (h r true) (h r false) (h' r true) (h' r false)
  simp only [objective,Fintype.sum_prod_type,Fintype.sum_bool]
  refine Finset.sum_lt_sum (fun r _ => ?_) ?_
  · exact (halves_add a b t r) ▸ (hr r).1
  · obtain ⟨r,i,j,hi,hj,hne⟩ := hm
    have hh := (hr r).2 (halves_directions
      (root_pos hw (h r true) (h' r true) p)
      (root_pos hw (h r false) (h' r false) p) ht hi hj hne)
    rw [halves_add] at hh
    exact ⟨r,Finset.mem_univ r,hh⟩

end FiniteHeightGrids
