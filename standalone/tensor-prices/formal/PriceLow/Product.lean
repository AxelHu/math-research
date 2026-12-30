module

public import PriceLow.Cyclic

/-! Splitting a mixed difference between its two coordinates. The
argument uses integral group rings and applies to arbitrary abelian
groups. There is no division by a binomial coefficient. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Low

open PhasePrices.Polar

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {r s n : ℕ}

/-- Exterior product of two integer tables. -/
def box (x : Table ℤ G) (y : Table ℤ H) : Table ℤ (G × H) :=
  push ℤ (AddMonoidHom.inl G H) x * push ℤ (AddMonoidHom.inr G H) y

theorem box_pt (x : G) (y : H) : box (pt ℤ x) (pt ℤ y) = pt ℤ (x,y) := by
  simp [box,push_pt,← pt_sum]

theorem box_eval (f : G → ℤ) (g : H → ℤ) (x : Table ℤ G) (y : Table ℤ H) :
    eval (fun z : G × H => f z.1 * g z.2) (box x y) = eval f x * eval g y := by
  induction x using table_ind with
  | point a =>
    induction y using table_ind with
    | point b => rw [box_pt,eval_pt,eval_pt,eval_pt]
    | add y z hy hz =>
      rw [show box (pt ℤ a) (y+z) = box (pt ℤ a) y + box (pt ℤ a) z by
        simp [box,mul_add],map_add,hy,hz,map_add,mul_add]
    | smul c y hy =>
      rw [show box (pt ℤ a) (c • y) = c • box (pt ℤ a) y by
        rw [box,box,push_scale,mul_smul_comm],map_smul,hy,map_smul,mul_smul_comm]
  | add x z hx hz =>
    rw [show box (x+z) y = box x y + box z y by simp [box,add_mul],
      map_add,hx,hz,map_add,add_mul]
  | smul c x hx =>
    rw [show box (c • x) y = c • box x y by rw [box,box,push_scale,smul_mul_assoc],
      map_smul,hx,map_smul,smul_mul_assoc]

private theorem box_step (x : Table ℤ G) (y : Table ℤ H) (a : G × H) :
    box x y * step ℤ a =
      box (x * step ℤ a.1) (y * pt ℤ a.2) + box x (y * step ℤ a.2) := by
  rw [show step ℤ a = box (pt ℤ a.1) (pt ℤ a.2) - 1 by rw [box_pt]; rfl]
  simp only [box,step,map_mul,map_sub,map_one]
  ring

/-- A mixed step spends one difference on either axis. Thus a test
closed under addition can be verified on rectangles alone. -/
theorem box_ind (P : Table ℤ (G × H) → Prop)
    (hadd : ∀ x y, P x → P y → P (x+y))
    (x : Table ℤ G) (y : Table ℤ H)
    (hx : x ∈ aug ℤ G ^ r) (hy : y ∈ aug ℤ H ^ s)
    (v : Fin n → G × H)
    (base : ∀ i j : ℕ, i+j = r+s+n →
      ∀ u ∈ aug ℤ G ^ i, ∀ w ∈ aug ℤ H ^ j, P (box u w)) :
    P (box x y * ∏ l, step ℤ (v l)) := by
  induction n generalizing r s x y with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    exact base r s rfl x hx y hy
  | succ n ih =>
    rw [Fin.prod_univ_succ,← mul_assoc,box_step,add_mul]
    apply hadd
    · apply ih (r := r+1) (s := s)
      · rw [pow_succ]
        exact Ideal.mul_mem_mul hx (step_mem _)
      · exact Ideal.mul_mem_right _ _ hy
      · intro i j h
        exact base i j (by omega)
    · apply ih (r := r) (s := s+1)
      · exact hx
      · rw [pow_succ]
        exact Ideal.mul_mem_mul hy (step_mem _)
      · intro i j h
        exact base i j (by omega)

end PhasePrices.Low
