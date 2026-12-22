import CutOverlaps.HistoryPackTerm
import CutOverlaps.PlaneGainTurns

/-! The pivot of the suffix depends only on its visible label. The
hidden corrections therefore add as independent complex summands.
The return to the principal branch costs a bounded integer. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open GroupGain Phase
variable [Nonempty A] {q : Step.Planar f K} {L : Bool → Word A l} {b : ℕ}
    {B C δ ε : ℝ}

open Line.Packets (core)
variable (d : Distortion.Data f K) (read : Reading L q) (ho : o ∈ K)
variable (cost : LogBound d C δ) (small : Curve.radius d b ≤ δ)

include d read ho cost small in
theorem single_near (a : Mark A b) (v : Word A b) (hx : x ∈ K) (hy : y ∈ K)
    (close : dist x y ≤ Curve.radius d b) :
    Nearby (deriv (product f (single L a v)) x)
      (term q L o b a.1 a.2 v + phase f a.1.2 y) (2 * (C * Curve.radius d b)) := by
  have eq : product f (single L a v) = product f (core L a v) ∘ product f a.1.2 := by
    change product f (Fin.append a.1.1 (Fin.append (L a.2) (Fin.append v a.1.2))) = _
    simp only [core,product_append,Function.comp_assoc]
  rw [eq,chain d _ _ hx,two_mul]
  exact (cost _ (Curve.forward d a.1.2 hx) (Curve.forward d a.1.2 ho)
    small (Curve.cylinder_bound d a.1.2 hx ho) _ (term_exp d read ho a.1 a.2 v)).mul
      (cost _ hx hy small close _ (phase_exp d a.1.2 hy))

omit [Nonempty A] in
theorem plane_sum_step {Z : (Word A b × Word A b) → Bool → Word A b → ℂ}
    (w : Groups A b (n+1)) :
    PlaneGain.selected Z (n+1) w =
      Z (w.1 0).1 (w.1 0).2 (w.2 0) + PlaneGain.selected Z n (GroupGain.tail w) := by
  rw [PlaneGain.selected,Fin.sum_univ_succ]
  rfl

include d read ho cost small in
theorem recover (cap : Cap q B) (nn : 0 ≤ B) (n : ℕ) (hx : x ∈ K) :
    ∃ offset : (Fin n → Mark A b) → ℂ, ∀ w : Groups A b n,
      Nearby (deriv (product f (spell L n w)) x)
        (PlaneGain.selected (term q L o b) n w + offset w.1)
        (n * (2 * (C * Curve.radius d b))) ∧
      |(PlaneGain.selected (term q L o b) n w + offset w.1).im| ≤
        n * (B + Real.pi + Real.pi) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,fun w => ⟨⟨0,?_,?_⟩,?_⟩⟩
    · change Complex.exp 0 = deriv id x
      simp
    · simp [PlaneGain.selected]
    simp [PlaneGain.selected]
  | succ n ih =>
    obtain ⟨offset,back⟩ := ih
    let correction (a : Fin (n+1) → Mark A b) :=
      phase f (a 0).1.2 (Curve.pivot f x n (Fin.tail a)) + offset (Fin.tail a)
    refine ⟨correction,?_⟩
    intro w
    let r := GroupGain.tail w
    let a := w.1 0
    let v := w.2 0
    let t := spell L n r
    have pv := Curve.pivot_mem d r.1 hx
    have front := single_near d read ho cost small a v (Curve.forward d t hx)
      pv (Curve.pivot_close d L r hx)
    let Y := term q L o b a.1 a.2 v + phase f a.1.2 (Curve.pivot f x n r.1)
    let X := PlaneGain.selected (term q L o b) n r + offset r.1
    have sums : PlaneGain.selected (term q L o b) (n+1) w + correction w.1 = Y + X := by
      rw [plane_sum_step,add_add_add_comm]
      rfl
    have word : product f (spell L (n+1) w) = product f (single L a v) ∘ product f t :=
      product_append f (single L a v) t
    rw [sums,Nat.cast_succ,word,chain d _ _ hx]
    constructor
    · rw [add_mul,one_mul,add_comm ((n:ℝ) * _)]
      exact front.mul (back r).1
    have ang : |Y.im| ≤ B + Real.pi + Real.pi := by
      rw [show Y.im = (term q L o b a.1 a.2 v).im +
          (phase f a.1.2 (Curve.pivot f x n r.1)).im from rfl]
      exact (abs_add_le _ _).trans
        (add_le_add (term_angle d ho cap nn _ _ _) (phase_im _ _ _))
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans ((add_le_add ang (back r).2).trans_eq (by ring))

include d read ho cost small in
theorem folded (cap : Cap q B) (nn : 0 ≤ B) (n : ℕ) (hx : x ∈ K)
    (fine : (n:ℝ) * (2 * (C * Curve.radius d b)) ≤ 1) :
    ∃ offset : (Fin n → Mark A b) → ℂ, ∀ w : Groups A b n,
      ∃ k : ℤ, |k| ≤ (⌈(n:ℝ) * (B+Real.pi+Real.pi) + 5⌉₊ : ℤ) ∧
        dist (phase f (spell L n w) x)
          (PlaneGain.selected (term q L o b) n w + offset w.1 +
            (k:ℂ) * (2*Real.pi*Complex.I)) ≤ (n:ℝ) * (2 * (C * Curve.radius d b)) := by
  obtain ⟨offset,approx⟩ := recover d read ho cost small cap nn n hx
  refine ⟨offset,fun w => ?_⟩
  obtain ⟨⟨z,eq,close⟩,bound⟩ := approx w
  obtain ⟨k,price,le⟩ := PlaneGain.turns (close.trans fine) bound
  rw [eq] at le
  exact ⟨k,price,le.trans close⟩

end CutOverlaps.History.Plane
