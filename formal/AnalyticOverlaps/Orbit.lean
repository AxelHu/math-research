import AnalyticOverlaps.Multiplicity

/-! An infinite critical orbit gives sparse critical fibers at every late time. -/

noncomputable section
namespace AnalyticOverlaps.BranchData

open Function Finset
variable {X : Type*} (D : BranchData X)

/-- Possible times a trajectory from a fiber over the chosen forward orbit can
meet the point d. The terminal time is allowed to vary. -/
def meetings (c d : X) (t : ℕ) : Set ℕ :=
  {j | ∃ n : ℕ, t ≤ n ∧ j ≤ n ∧ D.f^[n-j] d = D.f^[n-t] c}

theorem one_meeting {c : X} (hinj : Injective (fun n : ℕ => D.f^[n] c))
    (d : X) (t : ℕ) : (D.meetings c d t).Subsingleton := by
  rintro j ⟨m, htm, hj, he⟩ k ⟨n, htn, hk, hf⟩
  have h : D.f^[(n-k)+(m-t)] c = D.f^[(m-j)+(n-t)] c := by
    rw [iterate_add_apply, ← he, ← iterate_add_apply, Nat.add_comm,
      iterate_add_apply, hf, ← iterate_add_apply]
  have := hinj h
  omega

theorem cutoff {c : X} (hinj : Injective (fun n : ℕ => D.f^[n] c))
    (T : ℕ) : ∃ M : ℕ, ∀ n t j : ℕ, t ≤ T → t ≤ n → j < n →
      ∀ x : X, D.f^[n] x = D.f^[n-t] c → 1 < D.e (D.f^[j] x) → j < M := by
  have hfin := (range (T+1)).finite_toSet.biUnion (fun t _ =>
    D.finiteCritical.biUnion (fun d _ => (D.one_meeting hinj d t).finite))
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M+1, ?_⟩
  intro n t j ht htn hj x hx hc
  apply Nat.lt_succ_of_le
  apply hM
  apply Set.mem_iUnion.mpr
  refine ⟨t, Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
  apply Set.mem_iUnion.mpr
  refine ⟨D.f^[j] x, Set.mem_iUnion.mpr ⟨hc, n, htn, hj.le, ?_⟩⟩
  rwa [← iterate_add_apply, Nat.sub_add_cancel hj.le]

theorem mult_stops {M n : ℕ} (hle : M ≤ n) {x : X}
    (h : ∀ j < n, 1 < D.e (D.f^[j] x) → j < M) :
    D.mult n x = D.mult M x := by
  induction n, hle using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have he : D.e (D.f^[n] x) = 1 := by
      have he' := h n (Nat.lt_succ_self n)
      have hp := D.positive (D.f^[n] x)
      omega
    rw [mult_succ, he, mul_one]
    exact ih fun j hj => h j (by omega)

def ramified (n : ℕ) (y : X) : Finset X :=
  (D.fiber n y).filter (fun x => 1 < D.mult n x)

@[simp] theorem mem_ramified {n : ℕ} {x y : X} :
    x ∈ D.ramified n y ↔ D.f^[n] x = y ∧ 1 < D.mult n x := by
  simp [ramified]

def weight (n : ℕ) (y : X) : ℕ := ∑ x ∈ D.ramified n y, D.mult n x

/-- The cutoff and the weight bound do not depend on the terminal time. -/
theorem sparse {c : X} (hinj : Injective (fun n : ℕ => D.f^[n] c))
    (T : ℕ) : ∃ M C : ℕ, ∀ n ≥ M, ∀ t ≤ T, D.weight n (D.f^[n-t] c) ≤ C := by
  obtain ⟨M, hM⟩ := D.cutoff hinj T
  refine ⟨M+T, ∑ x ∈ D.critical M, D.mult M x, ?_⟩
  intro n hn t ht
  have he (x : X) (hx : x ∈ D.ramified n (D.f^[n-t] c)) :
      D.mult n x = D.mult M x :=
    D.mult_stops (by omega) (fun j hj => hM n t j ht (by omega) hj x
      (D.mem_ramified.mp hx).1)
  unfold weight
  rw [sum_congr rfl he]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro x hx
  rw [D.mem_critical, ← he x hx]
  exact (D.mem_ramified.mp hx).2

theorem critical_target (hsurj : Surjective D.f) {c : X} (hc : 1 < D.e c)
    {t n : ℕ} (ht : t < n) :
    ∃ x ∈ D.critical n, D.f^[n] x = D.f^[n-t] c := by
  obtain ⟨x, hx⟩ := hsurj.iterate t c
  refine ⟨x, D.mem_critical.mpr ((D.critical_iff n x).mpr
    ⟨t, ht, hx.symm ▸ hc⟩), ?_⟩
  calc
    D.f^[n] x = D.f^[n-t+t] x := by rw [Nat.sub_add_cancel ht.le]
    _ = _ := by rw [iterate_add_apply, hx]

end AnalyticOverlaps.BranchData
