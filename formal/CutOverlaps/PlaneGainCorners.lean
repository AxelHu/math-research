import CutOverlaps.PlaneGainBatch
import CutOverlaps.GroupGainTransport

/-! The integer recording the branch of a logarithm has a finite
alphabet. Once it and the other markers are fixed, one scalar local
list in each coordinate suffices. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells
open Phase
open scoped Classical

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] {L M : ℕ}

def Nearby (L : ℕ) (z w : ℂ) : Prop :=
  |z.re - w.re| ≤ period L ∧ |z.im - w.im| ≤ period L

theorem near_of_dist {z w : ℂ} (h : dist z w ≤ period L) : Nearby L z w := by
  rw [dist_eq_norm] at h
  exact ⟨(Complex.abs_re_le_norm (z-w)).trans h,(Complex.abs_im_le_norm (z-w)).trans h⟩

theorem corners {x y v w t : ℂ} (a : dist x (v+t) ≤ period L)
    (b : dist y (w+t) ≤ period L) (c : Nearby L x y) :
    |v.re-w.re| ≤ (3:ℕ) * period L ∧ |v.im-w.im| ≤ (3:ℕ) * period L := by
  obtain ⟨r₁,i₁⟩ := near_of_dist a
  obtain ⟨r₂,i₂⟩ := near_of_dist b
  simp only [Complex.add_re,Complex.add_im] at r₁ i₁ r₂ i₂
  have r := shift_error (C := 1) (x' := v.re) (y' := w.re) (t := t.re)
    (by simpa only [Nat.cast_one,one_mul] using r₁)
    (by simpa only [Nat.cast_one,one_mul] using r₂) c.1
  have i := shift_error (C := 1) (x' := v.im) (y' := w.im) (t := t.im)
    (by simpa only [Nat.cast_one,one_mul] using i₁)
    (by simpa only [Nat.cast_one,one_mul] using i₂) c.2
  exact ⟨r,i⟩

theorem winding (k : X → ℤ) (bound : ∀ x, |k x| ≤ (M:ℤ)) (R : Cells X) :
    entropy μ univ (label k) R ≤ loss (2*M+1) := by
  have list : Lists (label k) R (2*M+1) := by
    intro x
    let values (i : Fin (2*M+1)) := {z | k z = (i.val:ℤ) - M}
    refine ⟨Finset.univ.image values,Finset.card_image_le.trans (by simp),?_⟩
    intro y _
    have lim := abs_le.mp (bound y)
    let i : Fin (2*M+1) := ⟨(k y + M).toNat,by omega⟩
    have eq : (i.val:ℤ) - M = k y := by dsimp only [i]; omega
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    unfold values
    rw [eq]
    rfl
  have h := list.price μ (by omega) MeasurableSet.univ
  rw [probReal_univ,one_mul] at h
  exact h

theorem box_price (R : Cells X) (f : X → ℂ)
    (small : ∀ z w, w ∈ R.atPoint z →
      |(f w).re - (f z).re| ≤ (3:ℕ) * period L ∧ |(f w).im - (f z).im| ≤ (3:ℕ) * period L) :
    entropy μ univ (label (fun x => planeBin L (f x))) R ≤ 2 * loss 7 := by
  let a := label (fun x => bin L (f x).re)
  let b := label (fun x => bin L (f x).im)
  have same : label (fun x => planeBin L (f x)) = a.pair b := by
    apply Cells.ext
    intro x
    ext y
    exact (Prod.mk.injEq _ _ _ _).to_iff
  have left := local_list (C := 3) (L := L) (fun x => (f x).re) R
    (fun z w hw => (small z w hw).1)
  have right := local_list (C := 3) (L := L) (fun x => (f x).im) R
    (fun z w hw => (small z w hw).2)
  have u := left.price μ (by decide) MeasurableSet.univ
  have v := right.price μ (by decide) MeasurableSet.univ
  rw [probReal_univ,one_mul] at u v
  rw [same,two_mul]
  exact (Shared.pair μ a b R).trans (add_le_add u v)

end CutOverlaps.PlaneGain
