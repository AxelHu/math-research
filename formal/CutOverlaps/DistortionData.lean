import CutOverlaps.CompactSecant

/-! All one-letter constants follow from the hypotheses on
the original analytic maps, with no connectedness assumption
on the compact invariant set. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Distortion
open Components

variable {A 𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜}

structure Data (g : A → 𝕜 → 𝕜) (Z : Set 𝕜) where
  C : ℝ
  big : 1 ≤ C
  ρ : ℝ
  small : ρ ∈ Ioo (0:ℝ) 1
  compact : IsCompact Z
  forward : ∀ a, MapsTo (g a) Z Z
  diff : ∀ a, ∀ x ∈ Z, DifferentiableAt 𝕜 (g a) x
  step : ∀ a, ∀ x ∈ Z, ∀ y ∈ Z, Step (g a) x y C ρ

theorem common [Fintype A]
    (one : ∀ a, ∃ C ρ : ℝ, 1 ≤ C ∧ ρ ∈ Ioo (0:ℝ) 1 ∧
      ∀ x ∈ Z, ∀ y ∈ Z, Step (g a) x y C ρ) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ ρ ∈ Ioo (0:ℝ) 1 ∧
      ∀ a, ∀ x ∈ Z, ∀ y ∈ Z, Step (g a) x y C ρ := by
  classical
  have all (s : Finset A) : ∃ C ρ : ℝ, 1 ≤ C ∧ ρ ∈ Ioo (0:ℝ) 1 ∧
      ∀ a ∈ s, ∀ x ∈ Z, ∀ y ∈ Z, Step (g a) x y C ρ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1/2,le_rfl,by norm_num [mem_Ioo],by simp⟩
    | @insert a s _ ih =>
      obtain ⟨C,ρ,p,q,h⟩ := one a
      obtain ⟨D,σ,p',q',t⟩ := ih
      refine ⟨max C D,max ρ σ,p.trans (le_max_left _ _),
        ⟨q.1.trans_le (le_max_left _ _),max_lt q.2 q'.2⟩,?_⟩
      intro b hb x hx y hy
      rcases Finset.mem_insert.mp hb with rfl | sub
      · exact (h x hx y hy).mono (le_max_left _ _) (le_max_left _ _)
      exact (t b sub x hx y hy).mono (le_max_right _ _) (le_max_right _ _)
  obtain ⟨C,ρ,p,q,h⟩ := all Finset.univ
  exact ⟨C,ρ,p,q,fun a => h a (Finset.mem_univ _)⟩

theorem analytic [Fintype A] (r : RegularSystem g I J) (compact : IsCompact Z)
    (sub : Z ⊆ J) (forward : ∀ a, MapsTo (g a) Z Z)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1) :
    Nonempty (Data g Z) := by
  have der (a) (x) (hx : x ∈ Z) : 0 < ‖deriv (g a) x‖ ∧ ‖deriv (g a) x‖ < 1 := by
    obtain ⟨d,live,h⟩ := r.regular a x (sub hx)
    exact ⟨norm_pos_iff.mpr (h.hasDerivAt.deriv.symm ▸ live),small a x hx⟩
  obtain ⟨C,ρ,pos,lt,bound⟩ := common (g := g) fun a => uniform_secant compact (smooth a)
    (der a) ((r.injective a).mono sub) (fun x hx y hy => r.strict a x (sub hx) y (sub hy))
  exact ⟨C,pos,ρ,lt,compact,forward,fun a x hx => (smooth a x hx).differentiableAt,bound⟩

end CutOverlaps.Distortion
