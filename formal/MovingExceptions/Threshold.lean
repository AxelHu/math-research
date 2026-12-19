import MovingExceptions.Profile

/-! An upper cutoff on the costs in the dimension minimum. The parameter
r is the rank of the source map, k is the output dimension, and v(i)
is the rank of the source map on the i-th test subspace. -/
namespace MovingExceptions

variable {I : Type*}

/-- Only tests of price at most k can obstruct a rank-k observation. -/
def candidates (v : I → ℕ) (h : I → ℝ) (r k : ℕ) : Set ℕ :=
  insert r {n | ∃ i, h i ≤ k ∧ n = v i + ⌈h i⌉₊}

noncomputable def threshold (v : I → ℕ) (h : I → ℝ) (r k : ℕ) : ℕ :=
  sInf (candidates v h r k)

theorem threshold_le_rank (v : I → ℕ) (h : I → ℝ) (r k : ℕ) :
    threshold v h r k ≤ r :=
  Nat.sInf_le (Set.mem_insert _ _)

theorem threshold_lower {v : I → ℕ} {h : I → ℝ} {r k n : ℕ} :
    n ≤ threshold v h r k ↔ n ≤ r ∧ ∀ i, h i ≤ k → n ≤ v i + ⌈h i⌉₊ := by
  constructor
  · intro hle
    refine ⟨hle.trans (threshold_le_rank v h r k),?_⟩
    intro i hi
    exact hle.trans (Nat.sInf_le (Set.mem_insert_of_mem _ ⟨i,hi,rfl⟩))
  · rintro ⟨hr,hh⟩
    have hm : threshold v h r k ∈ candidates v h r k :=
      Nat.sInf_mem ⟨r,Set.mem_insert _ _⟩
    rcases hm with he | ⟨i,hi,he⟩
    · exact he.symm ▸ hr
    exact he.symm ▸ hh i hi

theorem ceil_le_threshold {v : I → ℕ} {h : I → ℝ} {r k : ℕ} {t : ℝ}
    (ht : t ≤ r) (hprice : ∀ i, t ≤ (v i : ℝ) + h i) :
    ⌈t⌉₊ ≤ threshold v h r k := by
  refine threshold_lower.mpr ⟨Nat.ceil_le.mpr ht,?_⟩
  intro i _
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add]
  exact (hprice i).trans (add_le_add_right (Nat.le_ceil _) _)

theorem threshold_full {v : I → ℕ} {h : I → ℝ} {r k : ℕ}
    (hfull : ∀ i, v i = r ∨ (k : ℝ) < h i) :
    threshold v h r k = r := by
  apply le_antisymm (threshold_le_rank v h r k)
  refine threshold_lower.mpr ⟨le_rfl,?_⟩
  intro i hi
  have he := (hfull i).resolve_right hi.not_gt
  rw [he]
  exact Nat.le_add_right _ _

theorem threshold_falls {v : I → ℕ} {h : I → ℝ} {r j k : ℕ} (hjk : j ≤ k) :
    threshold v h r k ≤ threshold v h r j := by
  have ha := threshold_lower.mp (le_refl (threshold v h r k))
  exact threshold_lower.mpr ⟨ha.1,fun i hi => ha.2 i (hi.trans (Nat.cast_le.mpr hjk))⟩

theorem cost_limits_rank {u k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : (u : ℝ) + a ≤ k) :
    a ≤ k ∧ u + ⌈a⌉₊ ≤ k := by
  have h1 := Nat.ceil_le.mpr h
  rw [add_comm,Nat.ceil_add_natCast ha,add_comm] at h1
  exact ⟨le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) h,h1⟩

theorem threshold_loss {v : I → ℕ} {h : I → ℝ} {r k u : ℕ} {i : I}
    (ha : 0 ≤ h i) (he : (u : ℝ) + h i ≤ k) :
    threshold v h r k ≤ v i - u + k ∧ u + ⌈h i⌉₊ ≤ k := by
  obtain ⟨hi,hu⟩ := cost_limits_rank ha he
  have hb := (threshold_lower.mp (le_refl (threshold v h r k))).2 i hi
  exact ⟨by omega,hu⟩

end MovingExceptions
