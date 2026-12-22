import CutOverlaps.HistorySimFrame

/-! The normalized map and the dictionary letter are exactly
conjugate over the whole plane. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
namespace Frame
variable {A : Type*} (q : Frame A)

theorem rotate (i : A) (z : ℂ) :
    q.orthogonal i (embed z) = embed (q.phase i * z) := by
  change embed (q.phase i * embed.symm (embed z)) = _
  rw [embed.symm_apply_apply]

theorem act (i : A) (z : ℂ) :
    (q.marker i).act (embed z) = embed (q.a i * z) := by
  change q.radius i • q.orthogonal i (embed z) = _
  rw [q.rotate,←map_smul,Complex.real_smul,←mul_assoc,phase,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (q.positive i).ne')]

theorem step (i : A) (z : ℂ) :
    q.letter i (embed z) = embed (q.map i z) := by
  change embed (q.b i) + (q.marker i).act (embed z) = _
  rw [q.act,←map_add,add_comm]
  rfl

theorem product (n : ℕ) (w : Path A) (z : ℂ) :
    multiply q.letter n w (embed z) = embed (composeMaps q.map n w z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change multiply q.letter n w (q.letter (w n) (embed z)) = _
    rw [q.step,ih]
    rfl

theorem derivative (i : A) (z : ℂ) : deriv (q.map i) z = q.a i := by
  have d : HasDerivAt (q.map i) (q.a i) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (q.a i)).add_const (q.b i)
  exact d.deriv

theorem metric (i : A) (z w : ℂ) :
    dist (q.map i z) (q.map i w) = q.radius i * dist z w := by
  simp only [map,radius,dist_eq_norm,add_sub_add_right_eq_sub,←mul_sub,norm_mul]

theorem phases (n : ℕ) (w : Path A) (z : ℂ) :
    multiply q.orthogonal n w (embed z) =
      embed ((∏ i ∈ Finset.range n, q.phase (w i)) * z) := by
  induction n generalizing z with
  | zero => simp only [Finset.range_zero,Finset.prod_empty,one_mul]; rfl
  | succ n ih =>
    change multiply q.orthogonal n w (q.orthogonal (w n) (embed z)) = _
    rw [q.rotate,ih,Finset.prod_range_succ,mul_assoc]

end Frame
end CutOverlaps.History.Sim
