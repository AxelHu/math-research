import EntropySecondOrder.Noise

/-!
# A change of measure for one deleted perturbation

For the output k + F + V, move the omitted coordinate V into the
Gaussian input k. The tilted measure below has total mass one. This
normalization will imply the entropy bound in one use of log x ≤ x−1.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Noise
variable {α : Type*} [Fintype α] (P : Noise α) {s : ℝ}

def Separate (F V : α → ℤ) : Prop :=
  ∀ f : ℤ → ℤ → ℝ, (∑ a, P.p a * f (F a) (V a)) =
    ∑ a, P.p a * ∑ b, P.p b * f (F a) (V b)

variable {P} {F V : α → ℤ}

theorem Separate.split (h : P.Separate F V) (s : ℝ) (x : ℤ) :
    (∑ b, P.p b * P.mass s F (x-V b)) = P.mass s (F+V) x := by
  simp only [mass,Pi.add_apply,mul_sum]
  rw [h (fun y z => lattice s (x-(y+z))),sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_left_comm,sub_sub,add_comm (V b)]

def shiftedLaw (P : Noise α) (s : ℝ) (F V : α → ℤ) (z : α × ℤ) :=
  P.p z.1 * lattice s (z.2+V z.1) *
    P.mass s F (shifted F z) / P.mass s (F+V) (shifted (F+V) z)

theorem shiftedLaw_pos (P : Noise α) (hs : 0 < s) (F V : α → ℤ) (z : α × ℤ) :
    0 < P.shiftedLaw s F V z :=
  div_pos (mul_pos (mul_pos (P.pos _) (lattice_pos hs _)) (P.mass_pos hs _ _))
    (P.mass_pos hs _ _)

private def relocate (V : α → ℤ) : ℤ × α ≃ α × ℤ where
  toFun z := (z.2,z.1-V z.2)
  invFun z := (z.2+V z.1,z.1)
  left_inv z := by simp
  right_inv z := by simp

theorem Separate.slice (h : P.Separate F V) (hs : 0 < s) (l : ℤ) :
    (∑ a, P.shiftedLaw s F V (a,l-V a)) = lattice s l := by
  let f := fun y v => P.mass s F (l+y-v) / P.mass s (F+V) (l+y)
  calc
    _ = lattice s l * ∑ a, P.p a * f (F a) (V a) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [shiftedLaw,shifted,Pi.add_apply,sub_add_cancel,f]
      rw [show l - V a + F a = l + F a - V a by abel,
        show l - V a + (F a + V a) = l + F a by abel]
      ring
    _ = lattice s l := by
      rw [h f]
      have hu (a : α) : (∑ b, P.p b * f (F a) (V b)) = 1 := by
        simp only [f,← mul_div_assoc,← sum_div,h.split,
          div_self (P.mass_pos hs (F+V) (l+F a)).ne']
      simp only [hu,mul_one,P.total]

theorem Separate.total (h : P.Separate F V) (hs : 0 < s) :
    HasSum (P.shiftedLaw s F V) 1 := by
  let B := P.shiftedLaw s F V ∘ relocate V
  have he : (fun l => ∑' a, B (l,a)) = lattice s := by
    funext l
    rw [tsum_fintype]
    exact h.slice hs l
  have hm : Summable B := by
    refine (summable_prod_of_nonneg (show 0 ≤ B from
      fun z => (P.shiftedLaw_pos hs F V _).le)).mpr ⟨fun _ =>
        (hasSum_fintype _).summable, ?_⟩
    rw [he]
    exact (lattice_total hs).summable
  have hb : (∑' z, B z) = 1 := hm.tsum_prod.trans
    ((congrArg (fun f : ℤ → ℝ => ∑' l, f l) he).trans (lattice_total hs).tsum_eq)
  exact (relocate V).hasSum_iff.mp (hb ▸ hm.hasSum)

end Noise
end EntropySecondOrder.Example
