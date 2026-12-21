import AtomPerturbations.Shape
import Mathlib.Tactic.NormNum

/-! The m = 1 boundary uses a shifted tail index and three first-order data. -/

noncomputable section
namespace AtomPerturbations.Shape

variable {x y : Shape 1}

/-- Section 7. At index one read the gap, total q and z₂/q. Later
indices use z_{n+1}/q, with the unused components padded by zero. -/
def boundaryData (x : Shape 1) (n : ℕ) : ℝ × ℝ × ℝ :=
  (if n = 1 then gapMoment x.gap 1 else 0, if n = 1 then x.tail.total else 0,
    x.tail.power (n+1) / x.tail.total)

theorem matches_iff_boundary (hq : 0 < x.tail.total) :
    x.Matches y ↔ ∀ n, 1 ≤ n → x.boundaryData n = y.boundaryData n := by
  constructor
  · rintro ⟨hg, hd, e, he⟩ n _
    have ht : x.tail.total = y.tail.total := by
      unfold Tail.total
      rw [hd]
      exact congrArg (y.tail.diffuse + ·) (by
        simpa only [Tail.mass, he] using e.tsum_eq y.tail.size)
    simp only [boundaryData, gapMoment_congr hg, ht, Tail.power_of_equiv e he]
  · intro h
    have h₁ := h 1 le_rfl
    simp only [boundaryData, ↓reduceIte, Prod.mk.injEq] at h₁
    have ht : x.tail.total = y.tail.total := h₁.2.1
    refine ⟨gaps_of_moments ?_, Tail.matches_of_total_of_powers
      (by decide : 1 ≤ 2) ht ?_⟩
    · intro n hn hn'
      have he : n = 1 := by omega
      exact he.symm ▸ h₁.1
    · intro n hn
      have he := congrArg (fun z => z.2.2) (h (n-1) (by omega))
      simp only [boundaryData, Nat.sub_add_cancel (show 1 ≤ n by omega), ← ht] at he
      exact (div_left_inj' hq.ne').mp he

theorem first_boundary_difference (hq : 0 < x.tail.total) (h : ¬x.Matches y) :
    ∃! n, FirstDifference 1 x.boundaryData y.boundaryData n :=
  first_difference fun h' => h ((matches_iff_boundary hq).mpr h')

/-- The explicit three-row response in Section 7. Inputs are differences
of the gap, q and z₂/q respectively. -/
def boundaryRows (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1/24 + v.2.1/5 - 5*v.2.2/24,
   3*v.1/160 + 39*v.2.1/160 - 37*v.2.2/160,
   v.1/720 + 797*v.2.1/2880 - 343*v.2.2/1440)

/-- This check uses the displayed rational coefficients directly. -/
theorem boundaryRows_injective : Function.Injective boundaryRows := by
  rintro ⟨u, q, z⟩ ⟨u', q', z'⟩ h
  simp only [boundaryRows, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  simp only [Prod.mk.injEq]
  exact ⟨by linarith, by linarith, by linarith⟩

end AtomPerturbations.Shape
