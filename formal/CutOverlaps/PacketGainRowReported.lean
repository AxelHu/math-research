import DistinctPressure.RowTest

/-! Identify the finite collision report with the actual conditional
entropy of the output given both the independent template and the
coarse word. Zero-probability templates are allowed. -/

noncomputable section
namespace DistinctPressure.PacketGain
open CollisionSum Finset
open scoped Classical

variable {G X Y C : Type*} [Fintype G] [Fintype X] (q : G → ℝ) (p : X → ℝ)

def productMass (a : G × X) := q a.1 * p a.2

theorem joint_mass (v : G → X → Y) (g : G) (x : X) :
    mass (productMass q p) (fun a => (a.1,v a.1 a.2)) (g,x) = q g * mass p (v g) x := by
  simp only [mass,sum_filter,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [sum_eq_single g]
  · rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : v g y = v g x <;> simp [e,productMass]
  · intro g' _ ne
    simp [ne]
  · simp

theorem joint_entropy (v : G → X → Y) :
    entropy (productMass q p) (fun a => (a.1,v a.1 a.2)) =
      ∑ g, -(∑ x, q g * p x * Real.log (q g * mass p (v g) x)) / Real.log 2 := by
  rw [entropy,Fintype.sum_prod_type,← sum_neg_distrib,sum_quot]
  simp only [joint_mass,productMass]

theorem reported_eq (hp : ∀ x, 0 < p x) (coarse : X → C) (v : G → X → Y) :
    conditional (productMass q p) (fun a => (a.1,coarse a.2)) (fun a => v a.1 a.2) =
      reported p q coarse v := by
  have changeOrder :
      entropy (productMass q p) (fun a => ((a.1,coarse a.2),v a.1 a.2)) =
      entropy (productMass q p) (fun a => (a.1,(coarse a.2,v a.1 a.2))) := by
    apply entropy_same
    intro x y
    simp only [Prod.mk.injEq,and_assoc]
  rw [conditional,changeOrder,
    joint_entropy q p (fun g x => (coarse x,v g x)),
    joint_entropy q p (fun _ => coarse),← sum_sub_distrib,reported]
  refine sum_congr rfl fun g _ => ?_
  by_cases zero : q g = 0
  · simp [zero]
  have a (x : X) := Real.log_mul zero (mass_pos hp coarse x).ne'
  have b (x : X) := Real.log_mul zero (mass_pos hp (fun y => (coarse y,v g y)) x).ne'
  simp only [conditional,entropy,a,b,mul_add,sum_add_distrib,mul_assoc (q g),← mul_sum]
  ring

end DistinctPressure.PacketGain
