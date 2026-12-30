module
public import ChainComparison.Ring

/-!
# Coordinate supports and their reductions
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]

/-- Coordinates on the specified subset of a basis. -/
def coord (K : Type*) [CommRing K] (U : Set I) : Submodule K (I → K) where
  carrier := {x | ∀ i, i ∉ U → x i = 0}
  zero_mem' i _ := rfl
  add_mem' hx hy i hi := by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' c _ hx i hi := by rw [Pi.smul_apply, hx i hi, smul_zero]

section
variable {U V : Set I} {x y : I → R}

lemma coord_mem : x ∈ coord R U ↔ ∀ i, i ∉ U → x i = 0 := Iff.rfl

lemma coord_mono (h : U ⊆ V) : coord R U ≤ coord R V :=
  fun _ hx i hi => hx i fun h' => hi (h h')

/-- Delete the coordinates in U. -/
def erase (U : Set I) : (I → R) →ₗ[R] (I → R) := by
  classical
  exact { toFun := fun v i => if i ∈ U then 0 else v i
          map_add' := by intro a b; ext i; by_cases h : i ∈ U <;> simp [h]
          map_smul' := by intro c a; ext i; by_cases h : i ∈ U <;> simp [h] }

lemma erase_in {i : I} (hi : i ∈ U) (v : I → R) : erase U v i = 0 := by
  classical
  simp [erase,hi]

lemma erase_out {i : I} (hi : i ∉ U) (v : I → R) : erase U v i = v i := by
  classical
  simp [erase,hi]

lemma erase_mem (h : x ∈ coord R V) : erase U x ∈ coord R V := by
  intro i hi
  by_cases hu : i ∈ U
  · exact erase_in hu x
  · rw [erase_out hu, h i hi]

lemma erase_ker : erase U x = 0 ↔ x ∈ coord R U := by
  constructor
  · intro h i hi
    exact (erase_out hi x).symm.trans (congrFun h i)
  · intro h
    ext i
    by_cases hi : i ∈ U
    · exact erase_in hi x
    · exact (erase_out hi x).trans (h i hi)

lemma sub_erase (U : Set I) (x : I → R) : x - erase U x ∈ coord R U := by
  intro i hi
  rw [Pi.sub_apply,erase_out hi,sub_self]

@[simp] lemma erase_idem (U : Set I) (x : I → R) : erase U (erase U x) = erase U x := by
  ext i
  by_cases hi : i ∈ U
  · rw [erase_in hi,erase_in hi]
  · rw [erase_out hi]

variable (D : RingData R k)

lemma bar_mem (h : x ∈ coord R U) : bar D x ∈ coord k U := by
  intro i hi
  unfold bar
  rw [h i hi, map_zero]

@[simp] lemma bar_erase (U : Set I) (x : I → R) : bar D (erase U x) = erase U (bar D x) := by
  ext i
  by_cases hi : i ∈ U
  · rw [erase_in hi,show bar D (erase U x) i = D.red (erase U x i) from rfl,
      erase_in hi,map_zero]
  · rw [erase_out hi,show bar D (erase U x) i = D.red (erase U x i) from rfl,
      erase_out hi]
    rfl

lemma bar_lift {a : I → k} (ha : a ∈ coord k U) :
    ∃ x ∈ coord R U, bar D x = a := by
  obtain ⟨y,rfl⟩ := bar_surj D a
  exact ⟨_,sub_erase U y,by rw [bar_sub,bar_erase,erase_ker.mpr ha,sub_zero]⟩

lemma coord_div (h : x ∈ coord R U) (hz : bar D x = 0) :
    ∃ y ∈ coord R U, x = D.π • y := by
  obtain ⟨y,rfl⟩ := (bar_ker D).mp hz
  refine ⟨_,sub_erase U y,?_⟩
  rw [smul_sub,← map_smul,erase_ker.mpr h,sub_zero]

end

end Triple

end
end PhasePrices.ChainComparison
