import ContactProfiles.Maximum

/-! The compact quotient and the actual contacts of the original cone. -/

noncomputable section
open Set

namespace ContactProfiles

variable {X E Y : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized quotient data. The type Y ranges over the points of the cone.
The value of proj on the kernel of h is arbitrary. The evaluation identity
there says precisely that every admissible linear perturbation vanishes. -/
structure QuotientData (S : Section X E) (Y : Type*) where
  R : Y → ℝ
  h : Y → ℝ
  proj : Y → X
  eval : Y → E → ℝ
  R_nonneg : ∀ y, 0 ≤ R y
  h_nonneg : ∀ y, 0 ≤ h y
  old : ∀ y, R y = 0 → h y = 0
  scale : ∀ y p, eval y p = h y * S.A (proj y) p
  lower : ∀ y, 0 < h y → S.F (proj y) ≤ R y / h y

namespace QuotientData

variable {S : Section X E} (Q : QuotientData S Y)

/-- The actual locus, determined by equality on a positive fiber. -/
def actual : Set X :=
  {x | ∃ y, 0 < Q.h y ∧ Q.proj y = x ∧ Q.R y / Q.h y = S.F x}

def feasible (p : E) : Prop := ∀ y, 0 ≤ Q.R y + Q.eval y p

def newHeights (t : ℝ) : Set ℝ :=
  insert 0 {u | ∃ y, 0 < Q.h y ∧ 0 < Q.R y ∧ ∃ p, ‖p‖ ≤ t ∧
    Q.feasible p ∧ Q.R y + Q.eval y p = 0 ∧ Q.R y / Q.h y = u}

def actualProfile (t : ℝ) : ℝ := sSup (Q.newHeights t)

/-- Every attained height is strictly positive even if the compact quotient
has zeros that are limits of actual points. -/
theorem positive {x : X} (hx : x ∈ Q.actual) : 0 < S.F x := by
  obtain ⟨y, hy, _, he⟩ := hx
  have hR : 0 < Q.R y :=
    lt_of_le_of_ne (Q.R_nonneg y) fun h => hy.ne' (Q.old y h.symm)
  rw [← he]
  exact div_pos hR hy

theorem scaled_sum (y : Y) (p : E) (hy : 0 < Q.h y) :
    Q.R y + Q.eval y p = Q.h y * (Q.R y / Q.h y + S.A (Q.proj y) p) := by
  rw [Q.scale, mul_add, mul_div_cancel₀ _ hy.ne']

/-- Dense equality lifts suffice to test nonnegativity on the full section. -/
theorem feasible_iff (hd : Dense Q.actual) (p : E) :
    Q.feasible p ↔ S.Supports p := by
  constructor
  · intro h
    have hclosed : IsClosed {x | 0 ≤ S.F x + S.A x p} :=
      isClosed_le continuous_const (S.continuous_F.add (S.continuous_eval p))
    have hi : Q.actual ⊆ {x | 0 ≤ S.F x + S.A x p} := by
      rintro x ⟨y, hy, rfl, he⟩
      have hk := h y
      rw [Q.scaled_sum y p hy, he] at hk
      exact nonneg_of_mul_nonneg_right hk hy
    intro x
    exact closure_minimal hi hclosed (hd x)
  · intro hs y
    rcases (Q.h_nonneg y).eq_or_lt with hz | hy
    · rw [Q.scale, ← hz, zero_mul, add_zero]
      exact Q.R_nonneg y
    rw [Q.scaled_sum y p hy]
    exact mul_nonneg hy.le ((hs _).trans (add_le_add (Q.lower y hy) le_rfl))

/-- Equality in the lower-envelope inequality is forced at a contact. -/
theorem zero_iff (hd : Dense Q.actual) {p : E} (hf : Q.feasible p)
    {y : Y} (hy : 0 < Q.h y) :
    Q.R y + Q.eval y p = 0 ↔
      Q.R y / Q.h y = S.F (Q.proj y) ∧ S.Contact (Q.proj y) p := by
  have hs := (Q.feasible_iff hd p).mp hf
  rw [Q.scaled_sum y p hy, mul_eq_zero, or_iff_right hy.ne']
  constructor
  · intro h
    have h1 := Q.lower y hy
    have h2 := hs (Q.proj y)
    exact ⟨by linarith, hs, by linarith⟩
  · rintro ⟨he, _, hc⟩
    rwa [he]

/-- Equality holds for the sets of heights before taking either supremum. -/
theorem newHeights_eq (hd : Dense Q.actual) (t : ℝ) :
    Q.newHeights t = S.heights Q.actual t := by
  ext u
  constructor
  · rintro (rfl | ⟨y, hy, _, p, hp, hf, hc, rfl⟩)
    · exact Or.inl rfl
    obtain ⟨he, hz⟩ := (Q.zero_iff hd hf hy).mp hc
    exact Or.inr ⟨Q.proj y, ⟨y, hy, rfl, he⟩, p, hp, hz, he.symm⟩
  · rintro (rfl | ⟨x, hx, p, hp, hc, rfl⟩)
    · exact Or.inl rfl
    obtain ⟨y, hy, rfl, he⟩ := hx
    have hf := (Q.feasible_iff hd p).mpr hc.1
    have hR : 0 < Q.R y :=
      lt_of_le_of_ne (Q.R_nonneg y) fun h => hy.ne' (Q.old y h.symm)
    exact Or.inr ⟨y, hy, hR, p, hp, hf, (Q.zero_iff hd hf hy).mpr ⟨he, hc⟩, he⟩

theorem actualProfile_eq (hd : Dense Q.actual) (t : ℝ) :
    Q.actualProfile t = S.profile Q.actual t :=
  congrArg sSup (Q.newHeights_eq hd t)

theorem actualProfile_le [CompactSpace X] (hd : Dense Q.actual) (t : ℝ) :
    Q.actualProfile t ≤ S.omega t := by
  rw [Q.actualProfile_eq hd]
  exact S.profile_le_omega _ _

end QuotientData
end ContactProfiles
