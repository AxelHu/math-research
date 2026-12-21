import PhaseDetection.GlueRows

/-!
# One three-row step per binary digit

Write x and y for the two unit witnesses with disjoint supports on the
forcing set. The rows x and x-y are shared by all odd steps. For a
current value m, use (m+1)x-y, my, (m+1)x+my. Their observed entries
in the target column are m, m, 2m+1. Together with the two shared
rows they force the next value by cancellation on the forcing set.
Even steps still use an ordinary three-row addition.
-/

namespace PhaseDetection.Glue

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {j : J}

/-- The offset needed to increment after doubling costs only two rows
for the entire computation, independently of the number of one bits. -/
theorem AddColumn.odd_step (h : AddColumn L j) :
    ∃ B : Finset V, B.card ≤ 2 ∧ ∀ m : F, ∃ T : Finset V, T.card ≤ 3 ∧
      ∀ g, Respects L B g → Respects L T g → g j (m+m+1) = g j m + g j m + g j 1 := by
  classical
  obtain ⟨S, force, k, l, hkl, hk, hl⟩ := h
  obtain ⟨x, hx, hx0⟩ := hk.unit
  obtain ⟨y, hy, hy0⟩ := hl.unit
  refine ⟨{x, x-y}, ?_, fun m => ?_⟩
  · have h₁ := Finset.card_insert_le x {x-y}
    rw [Finset.card_singleton] at h₁
    exact h₁
  let u := (m+1) • x - y
  let v := m • y
  let w := (m+1) • x + v
  refine ⟨{u, v, w}, ?_, fun g anchors step => ?_⟩
  · have h₁ := Finset.card_insert_le u {v, w}
    have h₂ := Finset.card_insert_le v {w}
    rw [Finset.card_singleton] at h₂
    omega
  obtain ⟨A, ha⟩ := anchors.2 x (by simp)
  obtain ⟨B, hb⟩ := anchors.2 (x-y) (by simp)
  obtain ⟨U, hu⟩ := step.2 u (by simp)
  obtain ⟨D, hd⟩ := step.2 v (by simp)
  obtain ⟨W, hw⟩ := step.2 w (by simp)
  have zero : L j (U + D + A - B - W) = 0 := by
    apply force
    intro i hi
    rw [map_sub, map_sub, map_add, map_add, hu, hd, ha, hb, hw]
    by_cases hik : i = k
    · have hiy := hy0 i hi (hik ▸ hkl)
      simp only [u, v, w, map_add, map_sub, map_smul, hiy, smul_zero, sub_zero, add_zero,
        anchors.1]
      abel
    · have hix := hx0 i hi hik
      simp only [u, w, map_add, map_sub, map_smul, hix, smul_zero, zero_add, anchors.1]
      abel
  have um : L j u = m := by simp [u, hx, hy]
  have vm : L j v = m := by simp [v, hy]
  have wm : L j w = m+m+1 := by
    rw [show w = (m+1) • x + v from rfl, map_add, map_smul, vm, hx, smul_eq_mul, mul_one]
    abel
  rw [map_sub, sub_eq_zero, map_sub, map_add, map_add, hu, hd, ha, hb, hw, um, vm, wm,
    map_sub, hx, hy, sub_self, anchors.1, sub_zero] at zero
  exact zero.symm

/-- A fixed pair of shared rows, followed by at most three rows per bit. -/
theorem AddColumn.digits (h : AddColumn L j) (e n : ℕ) (small : n < 2^(e+1)) :
    ∃ R : Finset V, R.card ≤ 3 * e + 2 ∧
      ∀ g, Respects L R g → g j (n : F) = (n : F) * g j 1 := by
  classical
  obtain ⟨B, hB, inc⟩ := h.odd_step
  suffices ∃ R : Finset V, R.card ≤ 3 * e + 2 ∧ B ⊆ R ∧
      ∀ g, Respects L R g → g j (n : F) = (n : F) * g j 1 by
    obtain ⟨R, hR, _, good⟩ := this
    exact ⟨R, hR, good⟩
  induction e generalizing n with
  | zero =>
    refine ⟨B, hB, Finset.Subset.refl B, fun g hg => ?_⟩
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl
    · simp [hg.1]
    · simp
  | succ e ih =>
    have half : n / 2 < 2^(e+1) := by
      rw [pow_succ] at small
      omega
    obtain ⟨R, hR, hBR, rel⟩ := ih _ half
    let m : F := ↑(n / 2)
    have step : ∃ T : Finset V, T.card ≤ 3 ∧
        ∀ g, Respects L B g → Respects L T g → g j m = m * g j 1 →
          g j (n : F) = (n : F) * g j 1 := by
      have split : n = n / 2 + n / 2 ∨ n = n / 2 + n / 2 + 1 := by omega
      rcases split with even | odd
      · have eq : (n : F) = m + m := by
          simpa only [Nat.cast_add] using congrArg (Nat.cast (R := F)) even
        obtain ⟨T, hT, dbl⟩ := h.add_rows m m
        refine ⟨T, hT, fun g _ ht hm => ?_⟩
        rw [eq, dbl g ht, hm, add_mul]
      · have eq : (n : F) = m + m + 1 := by
          simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := F)) odd
        obtain ⟨T, hT, next⟩ := inc m
        refine ⟨T, hT, fun g hb ht hm => ?_⟩
        rw [eq, next g hb ht, hm, add_mul, add_mul, one_mul]
    obtain ⟨T, hT, next⟩ := step
    refine ⟨R ∪ T, ?_, hBR.trans Finset.subset_union_left, fun g hg => ?_⟩
    · have bound := Finset.card_union_le R T
      omega
    have old := hg.mono Finset.subset_union_left
    exact next g (old.mono hBR) (hg.mono Finset.subset_union_right) (rel g old)

end PhaseDetection.Glue
