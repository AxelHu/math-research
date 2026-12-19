import MovingExceptions.TensorPlane

/-! A linear system closed under fixing coordinates. The dimension of
its restriction to any translate of a coordinate plane is exactly the
dimension of the subspace supported on those free coordinates. -/
namespace MovingExceptions
open Module Submodule

variable {σ : Type*} {q : ℕ}

def supportedOn (I : Set σ) : Submodule ℝ ((σ → ℝ) → ℝ) where
  carrier := {f | ∀ x y, Set.EqOn x y I → f x = f y}
  add_mem' := by
    intro f g hf hg x y h
    exact congrArg₂ (· + ·) (hf x y h) (hg x y h)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun r _ hf x y h => congrArg (r • ·) (hf x y h)

noncomputable def part (A : Submodule ℝ ((σ → ℝ) → ℝ)) (I : Set σ) :=
  A ⊓ supportedOn I

theorem part_le (A : Submodule ℝ ((σ → ℝ) → ℝ)) (I : Set σ) : part A I ≤ A :=
  inf_le_left

instance partFinite (A : Submodule ℝ ((σ → ℝ) → ℝ)) [FiniteDimensional ℝ A] (I : Set σ) :
    FiniteDimensional ℝ (part A I) :=
  Submodule.finiteDimensional_of_le (part_le A I)

noncomputable def freeze (I : Set σ) (a x : σ → ℝ) : σ → ℝ := by
  classical
  exact fun i => if i ∈ I then x i else a i

def FreezingClosed (A : Submodule ℝ ((σ → ℝ) → ℝ)) : Prop :=
  ∀ f ∈ A, ∀ (I : Set σ) (a : σ → ℝ), f ∘ freeze I a ∈ A

theorem frozen_part {A : Submodule ℝ ((σ → ℝ) → ℝ)} (h : FreezingClosed A)
    {f} (hf : f ∈ A) (I : Set σ) (a : σ → ℝ) : f ∘ freeze I a ∈ part A I := by
  refine ⟨h _ hf I a,fun x y hxy => congrArg f ?_⟩
  funext i
  by_cases hi : i ∈ I
  · simp [freeze,hi,hxy hi]
  · simp [freeze,hi]

variable [DecidableEq σ]

theorem freeze_plane (a : σ → ℝ) (c : Fin q ↪ σ) (v : Fin q → ℝ) :
    freeze (Set.range c) a (a + axis c v) = a + axis c v := by
  funext j
  by_cases hj : j ∈ Set.range c
  · simp [freeze,hj]
  · simp [freeze,hj,axis_fixed c v hj]


theorem part_plane {A : Submodule ℝ ((σ → ℝ) → ℝ)} (h : FreezingClosed A)
    (a : σ → ℝ) (c : Fin q ↪ σ) :
    A.map (restricted a c) = (part A (Set.range c)).map (restricted a c) := by
  apply le_antisymm _ (Submodule.map_mono (part_le _ _))
  rintro _ ⟨f,hf,rfl⟩
  refine ⟨f ∘ freeze (Set.range c) a,frozen_part h hf _ a,?_⟩
  funext t
  exact congrArg f (freeze_plane a c t)

theorem coordinate_dimension {A : Submodule ℝ ((σ → ℝ) → ℝ)} [FiniteDimensional ℝ A]
    (h : FreezingClosed A) (a : σ → ℝ) (c : Fin q ↪ σ) :
    finrank ℝ (A.map (restricted a c)) = finrank ℝ (part A (Set.range c)) := by
  rw [part_plane h a c]
  apply finite_injection
  intro f hf hz
  funext x
  let t (i : Fin q) := x (c i) - a (c i)
  apply Eq.trans _ (congrFun hz t)
  apply hf.2
  rintro _ ⟨i,rfl⟩
  simp [axis_selected,t]

variable [Fintype σ]

theorem plane_dimension {A : Submodule ℝ ((σ → ℝ) → ℝ)} [FiniteDimensional ℝ A]
    (h : FreezingClosed A) (ha : ∀ f ∈ A, AnalyticOnNhd ℝ f Set.univ)
    (V : Submodule ℝ ((σ → ℝ) → ℝ)) [FiniteDimensional ℝ V] (hv : V ≤ A) :
    ∃ (q : ℕ) (a : σ → ℝ) (c : Fin q ↪ σ),
      q = finrank ℝ (gradientSpace (V : Set _) a) ∧
      finrank ℝ V ≤ finrank ℝ (part A (Set.range c)) := by
  obtain ⟨q,a,c,hq,hc⟩ := faithful_plane (V : Set _) (fun f hf => ha f (hv hf))
  refine ⟨q,a,c,hq,?_⟩
  have hi := finite_injection (restricted a c) V
    (fun f hf hz => hc f hf (fun t => congrFun hz t))
  rw [← hi,← coordinate_dimension h a c]
  exact finrank_mono (Submodule.map_mono hv)

end MovingExceptions
