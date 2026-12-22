import CutOverlaps.PlaneGainProjection
import CutOverlaps.StepPlaneInput
import CutOverlaps.GroupGainCarry

/-! Two independent integer carries cover a rectangular ambiguity.
The argument remains valid after any additive projection. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells
open scoped Classical

variable {X I : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    [AddCommGroup I] (μ : Measure X) [IsProbabilityMeasure μ]

theorem square_loss {n : ℕ} (hn : 0 < n) :
    loss (n*n) = 2 * loss n := by
  unfold GroupGain.loss bits
  rw [Nat.cast_mul,one_div,one_div,Real.log_inv,Real.log_inv,
    Real.log_mul (by positivity) (by positivity)]
  ring

theorem short_box {n : ℕ} (hn : 0 < n) (e : ℤ × ℤ →+ I) (f g : X → ℤ × ℤ)
    (left : ∀ x, (f x).1 ≤ (g x).1 ∧ (g x).1 < (f x).1 + n)
    (right : ∀ x, (f x).2 ≤ (g x).2 ∧ (g x).2 < (f x).2 + n) :
    GroupGain.cost μ (fun x => e (f x)) ≤ GroupGain.cost μ (fun x => e (g x)) + 2 * loss n := by
  have list : Lists (label (fun x => e (f x))) (label (fun x => e (g x))) (n*n) := by
    intro x
    let readings (i : Fin n × Fin n) := {z | e (f z) = e (g x) - e (i.1.val,i.2.val)}
    refine ⟨Finset.univ.image readings,Finset.card_image_le.trans (by simp),?_⟩
    intro y hy
    have same : e (g y) = e (g x) := hy
    have a := left y
    have b := right y
    let i : Fin n := ⟨((g y).1 - (f y).1).toNat,by omega⟩
    let j : Fin n := ⟨((g y).2 - (f y).2).toNat,by omega⟩
    have eq : g y - ((i.val:ℤ),(j.val:ℤ)) = f y := by
      apply Prod.ext <;> simp only [i,j,Prod.fst_sub,Prod.snd_sub] <;> omega
    refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
    unfold readings
    dsimp only
    rw [← same,← map_sub,eq]
    rfl
  have h := list.price μ (by positivity) MeasurableSet.univ
  rw [probReal_univ,one_mul] at h
  rw [← square_loss hn]
  exact (Shared.joint μ _ _).trans (add_le_add le_rfl h)

theorem carry_diff (L : ℕ) (e : Code) (u : X → ℤ × ℤ) (a b : X → ℂ) :
    GroupGain.cost μ (fun x => e (u x + planeBin L (a x - b x))) ≤
      GroupGain.cost μ (fun x => e (u x + (planeBin L (a x) - planeBin L (b x)))) + 2 := by
  have l : loss 2 = 1 := by
    rw [GroupGain.loss,bits,one_div,Real.log_inv,neg_neg,Nat.cast_ofNat,div_self log_two_pos.ne']
  have le := short_box μ (by decide : 0 < 2) e
    (fun x => u x + planeBin L (a x - b x))
    (fun x => u x + (planeBin L (a x) - planeBin L (b x)))
  rw [l,mul_one] at le
  apply le
  · intro x
    simp only [planeBin,Prod.fst_add,Prod.fst_sub,Complex.sub_re]
    have h := bin_difference L (a x).re (b x).re
    omega
  · intro x
    simp only [planeBin,Prod.snd_add,Prod.snd_sub,Complex.sub_im]
    have h := bin_difference L (a x).im (b x).im
    omega

theorem carry_all {n : ℕ} (hn : 0 < n) (L : ℕ) (f : X → Fin n → ℂ) :
    GroupGain.cost μ (fun x => ∑ i, planeBin L (f x i)) ≤
      GroupGain.cost μ (fun x => planeBin L (∑ i, f x i)) + 2 * loss n := by
  refine short_box μ hn (AddMonoidHom.id _) (fun x => ∑ i, planeBin L (f x i))
    (fun x => planeBin L (∑ i, f x i)) ?_ ?_
  · intro x
    simp only [planeBin,Prod.fst_sum,Complex.re_sum]
    exact bin_sum hn L (fun i => (f x i).re)
  · intro x
    simp only [planeBin,Prod.snd_sum,Complex.im_sum]
    exact bin_sum hn L (fun i => (f x i).im)

end CutOverlaps.PlaneGain
