module
public import CommutingLifts.SlopeLayers

/-!
# The stable image and the direct sum decomposition for the slope filtration
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Function Module
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {U S F Z : ℕ → Type*}
    [∀ n, AddCommGroup (U n)] [∀ n, Module K (U n)]
    [∀ n, AddCommGroup (S n)] [∀ n, Module K (S n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module K (F n)]
    [∀ n, AddCommGroup (Z n)] [∀ n, Module K (Z n)]


namespace Layers

variable (L : Layers K V U S F Z)

theorem absent (j : ℕ) {v : V} (hv : v ∈ LinearMap.range (L.into j)) :
    L.test j v = 0 := by
  obtain ⟨x, rfl⟩ := hv
  have h : L.restrict j (L.step j x) = 0 :=
    (L.exactU j _).mpr ⟨x, rfl⟩
  rw [← L.comm j x, L.atStep, h, map_zero]

/-- The stable image is intrinsic, even with infinitely many tests. -/
theorem stable :
    LinearMap.range (L.into 0) = ⨅ j, LinearMap.ker (L.test j) := by
  apply le_antisymm
  · exact le_iInf fun j v hv => L.absent j (L.range_mono (Nat.zero_le j) hv)
  · intro v hv
    exact L.early 0 fun j _ => (Submodule.mem_iInf _).mp hv j

theorem lift_detected (i : ℕ) {v : V} (hv : v ∈ LinearMap.range (L.lift i))
    (hz : L.test i v = 0) : v = 0 := by
  obtain ⟨x, rfl⟩ := hv
  have h : x = 0 := L.diagonal i (hz.trans (map_zero _).symm)
  rw [h, map_zero]

theorem independent : iSupIndep fun n => LinearMap.range (L.lift n) := by
  intro i
  apply Submodule.disjoint_def.mpr
  intro v hv h
  have hl : (⨆ j, ⨆ (_ : j ≠ i), LinearMap.range (L.lift j)) ≤
      LinearMap.ker (L.test i) := by
    refine iSup_le fun j => iSup_le fun hji => ?_
    rintro _ ⟨x, rfl⟩
    exact L.cross i j (Ne.symm hji) x
  exact L.lift_detected i hv (hl h)

/-- Sum of the first n lifted images. -/
def initial : ℕ → Submodule K V
  | 0 => ⊥
  | n+1 => initial n ⊔ LinearMap.range (L.lift n)

theorem initial_mono : Monotone L.initial :=
  monotone_nat_of_le_succ fun n => by
    change L.initial n ≤ L.initial n ⊔ LinearMap.range (L.lift n)
    exact le_sup_left

theorem initial_range (n : ℕ) : L.initial n ≤ LinearMap.range (L.into n) := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [initial]
    refine sup_le (ih.trans (L.range_mono (Nat.le_succ n))) ?_
    rintro _ ⟨x, rfl⟩
    exact L.lift_early n x

theorem disjoint_initial (n : ℕ) :
    Disjoint (LinearMap.range (L.into 0)) (L.initial n) := by
  induction n with
  | zero => rw [initial]; exact disjoint_bot_right
  | succ n ih =>
    rw [initial]
    apply Submodule.disjoint_def.mpr
    intro v hv hv'
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv'
    have h := L.absent n (L.range_mono (Nat.zero_le n) hv)
    rw [map_add, L.absent n (L.initial_range n hx), zero_add] at h
    rw [L.lift_detected n hy h, add_zero] at hv ⊢
    exact Submodule.disjoint_def.mp ih x hv hx

variable [∀ n, FiniteDimensional K (S n)]

theorem exhaust (n : ℕ) :
    LinearMap.range (L.into n) ≤
      LinearMap.range (L.into 0) ⊔ ⨆ j, LinearMap.range (L.lift j) := by
  induction n with
  | zero => exact le_sup_left
  | succ n ih =>
    intro v hv
    have h : L.test n v ∈ LinearMap.range (L.euler n) := by
      obtain ⟨x, rfl⟩ := hv
      exact ⟨L.restrict n x, (L.atStep n x).symm⟩
    rw [← L.test_range n] at h
    obtain ⟨y, hy⟩ := h
    have hm := L.lower (Submodule.sub_mem _ hv (L.lift_early n y))
      (by rw [map_sub]; exact sub_eq_zero.mpr hy.symm)
    have hsub := ih hm
    have hs : L.lift n y ∈ (⨆ j, LinearMap.range (L.lift j)) :=
      Submodule.mem_iSup_of_mem n ⟨y, rfl⟩
    simpa only [sub_add_cancel] using
      Submodule.add_mem _ hsub (Submodule.mem_sup_right hs)

/-- The stable part and the external lifts split the limit.
No hypothesis of injectivity for the original open extensions is used. -/
theorem split_limit : IsCompl (LinearMap.range (L.into 0))
    (⨆ j, LinearMap.range (L.lift j)) := by
  apply isCompl_iff.mpr
  constructor
  · apply Submodule.disjoint_def.mpr
    intro v hv hv'
    have hl : (⨆ j, LinearMap.range (L.lift j)) ≤ ⨆ i, L.initial i := by
      refine iSup_le fun j => le_iSup_of_le (j+1) ?_
      rw [initial]
      exact le_sup_right
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
      L.initial_mono.directed_le).mp (hl hv')
    exact Submodule.disjoint_def.mp (L.disjoint_initial n) v hv hn
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨n, hn⟩ := L.cover v
    exact L.exhaust n hn

end Layers

end Shift

end
end CommutingLifts
