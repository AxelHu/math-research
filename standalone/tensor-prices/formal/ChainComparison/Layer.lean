module
public import ChainComparison.Adapted

/-!
# Successive residue flags of an arbitrary chain
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]


variable (D : RingData R k)

/-- Residues of all solutions of πⁱ x ∈ Y. -/
def layer (n : ℕ) (Y : Submodule R (I → R)) : Submodule k (I → k) where
  carrier := {v | ∃ x, D.π ^ n • x ∈ Y ∧ bar D x = v}
  zero_mem' := ⟨0,by simp,bar_zero D⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by rw [smul_add]; exact Y.add_mem hx hy,bar_add D x y⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    obtain ⟨r,rfl⟩ := D.onto a
    exact ⟨r • x,by rw [smul_comm];exact Y.smul_mem _ hx,bar_smul D _ _⟩

lemma layer_mono (n : ℕ) : Monotone (layer D n (I := I)) := by
  rintro Y Z h _ ⟨x,hx,rfl⟩
  exact ⟨x,h hx,rfl⟩

lemma layer_succ (n : ℕ) (Y : Submodule R (I → R)) : layer D n Y ≤ layer D (n+1) Y := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,by rw [pow_succ',mul_smul];exact Y.smul_mem _ hx,rfl⟩

lemma layer_last (Y : Submodule R (I → R)) (x : I → R) :
    bar D x ∈ layer D 2 Y ↔ D.π ^ 2 • x ∈ Y := by
  constructor
  · rintro ⟨y,hy,h⟩
    rwa [← (soc_smul D).mpr h]
  · exact fun h => ⟨x,h,rfl⟩

lemma pull_layer {A : (J → R) ≃ₗ[R] (I → R)} {B : (J → k) ≃ₗ[k] (I → k)}
    (h : ∀ x, bar D (A x) = B (bar D x))
    (n : ℕ) (Y : Submodule R (I → R)) (u : J → k) :
    u ∈ layer D n (Y.comap A.toLinearMap) ↔ B u ∈ layer D n Y := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨A x,by rw [← map_smul];exact hx,h x⟩
  · rintro ⟨x,hx,hb⟩
    refine ⟨A.symm x,?_,B.injective ?_⟩
    · change A (_ • _) ∈ Y
      rwa [map_smul,A.apply_symm_apply]
    · rw [← h,A.apply_symm_apply,hb]

variable {α : Type*} [Fintype α] [LinearOrder α]
    {Y : α → Submodule R (I → R)}

/-- A single lift adapted to every step of one flag. -/
lemma simultaneous_lift (hY : Monotone Y) (n : ℕ) (u : I → k) :
    ∃ x, bar D x = u ∧ ∀ i, u ∈ layer D n (Y i) → D.π ^ n • x ∈ Y i := by
  by_cases h : ∃ i, u ∈ layer D n (Y i)
  · obtain ⟨i,⟨x,hx,rfl⟩,hi⟩ := Flags.first h
    exact ⟨x,rfl,fun j hj => hY (hi j hj) hx⟩
  · obtain ⟨x,hx⟩ := bar_surj D u
    exact ⟨x,hx,fun j hj => (h ⟨j,hj⟩).elim⟩

end Triple

end
end PhasePrices.ChainComparison
