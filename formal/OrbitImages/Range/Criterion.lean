import OrbitImages.Range.Rotated

/-! The no-loss condition for the rank model obtained from actual
derivatives. Turning this into a statement about image dimension also
uses the geometric dimension formulas in the manuscript. -/

open Module Set OrbitFlags OrbitLinear

namespace OrbitRange

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}

theorem criterion (u : ι → Orth E) (F₀ : E → F) (Ω : Set E) (hne : Ω.Nonempty) :
    let M := analytic u F₀ Ω hne
    (∀ s, 0 ≤ s → s ≤ (finrank ℝ E : ℝ) → M.lower s = M.upper s) ↔
    ∀ V : Submodule ℝ E,
      (range fun g : rotations u => V.map g.val.val.toLinearMap).Finite →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        ∀ A : Submodule ℝ E, (∀ g : rotations u, A.map g.val.val.toLinearMap = A) →
          (finrank ℝ (V ⊓ A : Submodule ℝ E) : ℝ) ≤
            M.rank V + t * ((finrank ℝ A : ℝ) - M.rank ⊤) := by
  intro M
  have htop : (subrank E).dim ⊤ = (finrank ℝ E : ℝ) := by rw [Rank.dim,subrank_top]
  rw [← htop,M.universal_iff]
  apply forall_congr'
  intro V
  have he : M.kernels V ↔
      (range fun g : rotations u => V.map g.val.val.toLinearMap).Finite :=
    analytic_kernels u F₀ Ω hne V
  rw [← he, test_iff_support subrank_zero (Nat.cast_nonneg _) (Nat.cast_le.mpr (M.rank_le ⊤))]
  rfl

theorem analytic_parameters (u : ι → Orth E) (F₀ : E → F) (Ω : Set E) (hne : Ω.Nonempty)
    {s x y δ : ℝ} (hs : 0 < s) (hd : s < finrank ℝ E) (hδ : 0 < δ) :
    let M := analytic u F₀ Ω hne
    M.lower s ≤ x → x ≤ y → y ≤ M.upper s →
    ∃ (p : Trial (Submodule ℝ E)) (u₁ u₂ : ℝ) (W₁ W₂ : Submodule ℝ E),
      M.valid s p ∧ M.cost s p = M.lower s ∧ 0 < u₁ ∧ u₁ ≤ u₂ ∧ u₂ ≤ 1 ∧
      (range fun g : rotations u => W₁.map g.val.val.toLinearMap).Finite ∧
      (range fun g : rotations u => W₂.map g.val.val.toLinearMap).Finite ∧
      M.score s p u₁ W₁ = M.path s p u₁ ∧ M.score s p u₂ W₂ = M.path s p u₂ ∧
      x ≤ M.path s p u₁ ∧ M.path s p u₁ < x+δ ∧
      y ≤ M.path s p u₂ ∧ M.path s p u₂ < y+δ ∧
      ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
        s*(1+2*ε) < (1-u₁)*s + u₁*finrank ℝ E ∧
        s*(1+2*ε) < (1-u₂)*s + u₂*finrank ℝ E := by
  intro M hx hxy hy
  have htop : (subrank E).dim ⊤ = (finrank ℝ E : ℝ) := by rw [Rank.dim,subrank_top]
  obtain ⟨p,a,b,v,w,hp,he,ha,hab,hb,hv,hw,rest⟩ :=
    M.parameters hs (hd.trans_eq htop.symm) hx hxy hy hδ
  rw [htop] at rest
  exact ⟨p,a,b,v,w,hp,he,ha,hab,hb,(analytic_kernels u F₀ Ω hne v).1 hv,
    (analytic_kernels u F₀ Ω hne w).1 hw,rest⟩

end OrbitRange
