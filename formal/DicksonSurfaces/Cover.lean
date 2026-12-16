import DicksonSurfaces.Bounds

/-! Noether's numerical estimate on a sequence of Kummer covers.
The existence of the covers with these invariants is a geometric input. -/

namespace DicksonSurfaces

theorem noether {b N v h pg irr K : ℝ}
    (lifts : b*N ≤ h) (formula : h = 10+10*pg-8*irr-K)
    (nonneg : 0 ≤ irr) (noeth : 2*pg-4 ≤ K) (volume : K ≤ b*v) :
    b*N ≤ 30+4*b*v := by
  linarith

theorem many_covers {N v : ℝ}
    (covers : ∀ B : ℝ, ∃ b h pg irr K : ℝ, B < b ∧
      b*N ≤ h ∧ h = 10+10*pg-8*irr-K ∧ 0 ≤ irr ∧ 2*pg-4 ≤ K ∧ K ≤ b*v) :
    N ≤ 4*v := by
  by_contra! ht
  obtain ⟨b,h,pg,irr,K,hb,lifts,formula,nn,noeth,vol⟩ := covers (30/(N-4*v))
  have hn : 30 < b*(N-4*v) := (div_lt_iff₀ (sub_pos.mpr ht)).mp hb
  linarith [noether lifts formula nn noeth vol]

/-- The two cost alternatives for an exceptional curve of the affine model. -/
theorem collapsed {k g e : ℤ} (hk : 0 ≤ k) (hg : 0 ≤ g) (he : e < 0)
    (adj : k + e = 2*g - 2) : -e ≤ 3*k ∨ (k = 0 ∧ g = 0 ∧ e = -2) := by
  omega

end DicksonSurfaces
