import AnalyticOverlaps.Sheets

/-! Three distinct critical fibers with small ramified weights force genus ≥ 2. -/

noncomputable section
namespace AnalyticOverlaps.Sheets

open Function Finset

variable {X : Type*} {D : BranchData X} {n : ℕ}
variable {J : Type*} [Fintype J] (Z : Sheets D n J)

theorem three {C : ℕ} (hk : 3 * C < Z.degree) {x y z : X}
    (hx : x ∈ D.critical n) (hy : y ∈ D.critical n) (hz : z ∈ D.critical n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcx : D.weight n (D.f^[n] x) ≤ C)
    (hcy : D.weight n (D.f^[n] y) ≤ C)
    (hcz : D.weight n (D.f^[n] z) ≤ C) :
    ∃ i, 2 ≤ Z.genus i := by
  classical
  by_contra h
  push Not at h
  have hu := Z.upper (fun i => Nat.le_of_lt_succ (h i))
  have hs : ({x,y,z} : Finset X) ⊆ D.critical n := by
    intro u hu'
    simp only [mem_insert, mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl <;> assumption
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := Z.charge)
    hs (fun _ _ _ => Nat.zero_le _)).trans hu
  simp only [sum_insert, mem_insert, mem_singleton, hxy, hxz, hyz, or_self,
    not_false_eq_true, sum_singleton] at hsum
  have h1 := Z.charge_lower hx
  have h2 := Z.charge_lower hy
  have h3 := Z.charge_lower hz
  omega

/-- The uniform bound is constructed solely from a single infinite critical
orbit. The component sets and their indexing types may change with n. -/
theorem large_degree (D : BranchData X) (hsurj : Surjective D.f)
    {c : X} (hc : 1 < D.e c) (hinj : Injective (fun m : ℕ => D.f^[m] c)) :
    ∃ M C : ℕ, ∀ n ≥ M, ∀ {J : Type*} [Fintype J] (Z : Sheets D n J),
      C < Z.degree → ∃ i, 2 ≤ Z.genus i := by
  obtain ⟨M, C, hs⟩ := D.sparse hinj 2
  refine ⟨M+3, 3*C, ?_⟩
  intro n hn J inst Z hk
  have hsn := hs n (by omega)
  obtain ⟨x, hx, hfx⟩ := D.critical_target hsurj hc (show 0 < n by omega)
  obtain ⟨y, hy, hfy⟩ := D.critical_target hsurj hc (show 1 < n by omega)
  obtain ⟨z, hz, hfz⟩ := D.critical_target hsurj hc (show 2 < n by omega)
  refine Z.three hk hx hy hz ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    have := hinj (hfx.symm.trans ((congrArg (D.f^[n]) h).trans hfy))
    omega
  · intro h
    have := hinj (hfx.symm.trans ((congrArg (D.f^[n]) h).trans hfz))
    omega
  · intro h
    have := hinj (hfy.symm.trans ((congrArg (D.f^[n]) h).trans hfz))
    omega
  · rw [hfx]
    exact hsn 0 (by decide)
  · rw [hfy]
    exact hsn 1 (by decide)
  · rw [hfz]
    exact hsn 2 (by decide)

end AnalyticOverlaps.Sheets
