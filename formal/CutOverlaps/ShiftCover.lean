import CutOverlaps.ShiftBoundary

/-! Each coordinate can use a different physical
translation. The chosen vector shift remains fixed
throughout the given product node. -/

noncomputable section
open Set
namespace CutOverlaps.Dictionary.Narrow
open Phase

theorem choice (n : ℕ) (a : ℝ) :
    ∃ j : Fin 3, digit n (-((j.val:ℝ)/3)) a = digit n (-((j.val:ℝ)/3)) (a+size n) := by
  by_contra! fail
  have f := fail 0
  have g := fail 1
  norm_num at f g
  obtain ⟨u,u0,u1⟩ := endpoint n 0 a (by simpa using f)
  obtain ⟨v,v0,v1⟩ := endpoint n (1/3) a g
  exact gap n u v (abs_le.mpr ⟨by linarith only [u0,v1],by linarith only [u1,v0]⟩)

theorem common (n : ℕ) (a : ℝ) :
    ∃ j : Fin 3, ∀ x ∈ Icc a (a+size n), ∀ y ∈ Icc a (a+size n),
      digit n (-((j.val:ℝ)/3)) x = digit n (-((j.val:ℝ)/3)) y := by
  obtain ⟨j,e⟩ := choice n a
  let g := digit n (-((j.val:ℝ)/3))
  have h (x : ℝ) (hx : x ∈ Icc a (a+size n)) : g a = g x :=
    le_antisymm (digit_mono _ _ hx.1) ((digit_mono _ _ hx.2).trans_eq e.symm)
  exact ⟨j,fun x hx y hy => (h x hx).symm.trans (h y hy)⟩

variable {Ω E K : Type*} [PseudoMetricSpace E] {n : ℕ} {C : Set Ω}

theorem vector (b : Dyadic.Chart E K) (X : Ω → E)
    (small : ∀ k, thin (fun x => b.atCoord k (X x)) (size n) C) :
    ∃ θ : K → Fin 3, ∀ x ∈ C, ∀ y ∈ C,
      (b.three θ).cell n (X x) = (b.three θ).cell n (X y) := by
  choose a ha using small
  choose θ h using fun k => common n (a k)
  exact ⟨θ,fun x hx y hy => funext fun k => h k _ (ha k x hx) _ (ha k y hy)⟩

end CutOverlaps.Dictionary.Narrow
