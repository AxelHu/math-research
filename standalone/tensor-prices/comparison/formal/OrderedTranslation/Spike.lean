module

public import OrderedTranslation.Isolation

@[expose] public section

/-!
# The exact threshold for one projective direction

In a frame with n transverse coordinates the function supported on the
chosen direction is attained in the derived layer exactly when the
layer degree exceeds n(p-1). The coefficient must survive in the
derived part of the layer. The statement is conditional on this
nonzero coefficient, since some layers have zero derived image.
-/

namespace OrderedPhases.Translation

open scoped Classical

variable {X I : Type*} [AddGroup X] {p r : ℕ} [Fact p.Prime]
  {g : Ambient (ZMod p)} {x₀ : X} {x : I → X}

noncomputable def spike (r : ℕ) (x₀ : X) (x : I → X)
    (g : Ambient (ZMod p)) : Functions X p := fun ℓ =>
  if ∀ i, ℓ (x i) = 0 then g ^ ((ℓ x₀).val ^ (r+1)) else 1

theorem spike_homogeneous (hg : g ∈ lowerCentralSeries _ r) :
    Homogeneous r (spike r x₀ x g) := by
  intro t ℓ
  by_cases ht : t = 0
  · simp [spike,ht,scale]
  have he : (∀ i, scale t ℓ (x i) = 0) ↔ ∀ i, ℓ (x i) = 0 := by
    simp [scale,ht]
  unfold spike
  rw [he]
  split
  · rw [← pow_mul]
    apply exponent_congr hg
    simp only [Nat.cast_pow,Nat.cast_mul,ZMod.natCast_zmod_val]
    change (t * ℓ x₀)^(r+1) = _
    rw [mul_pow,mul_comm]
  rw [one_pow]

theorem spike_iff [Fintype I] {a : Dual X p} {v : I → Dual X p}
    (fr : Frame x₀ x a v)
    (hg : g ∈ lowerCentralSeries _ r) (hn : g ∈ ⁅N (ZMod p),N (ZMod p)⁆)
    (hne : trunc _ (r+1) g ≠ 1) :
    (∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
      trunc _ (r+1) (spike r x₀ x g ℓ) = trunc _ (r+1) (C ℓ)) ↔
    Fintype.card I * (p-1) < r+1 := by
  constructor
  · rintro ⟨C,hC,he⟩
    have h := band_weight (universal_le ((universal X p).commutator_le_self hC))
    apply isolation_bound fr _ _ (bound_congr (bound_weight r h) (fun ℓ => (he ℓ).symm))
    · have ho : (1 : ZMod p).val = 1 := by
        rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
      simpa [spike,fr.origin,fr.kernel,ho] using hne
    intro ℓ hz
    rcases hz with hz|⟨i,hi⟩
    · simp [spike,hz]
      exact (trunc (Ambient (ZMod p)) (r+1)).map_one
    have hm : ¬ ∀ i, ℓ (x i) = 0 := fun h => hi (h i)
    simp [spike,hm]
    exact (trunc (Ambient (ZMod p)) (r+1)).map_one
  intro ht
  let S := insert x₀ (Finset.univ.image x)
  have le : S.card - 1 ≤ Fintype.card I := by
    have h := Finset.card_insert_le x₀ (Finset.univ.image x)
    have hi := Finset.card_image_le (f := x) (s := Finset.univ)
    rw [Finset.card_univ] at hi
    unfold S
    omega
  apply saturation (S := S) _ _ (spike_homogeneous hg) _
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ le) ht)
  · intro ℓ
    unfold spike
    split
    · exact Subgroup.pow_mem _ hg _
    exact Subgroup.one_mem _
  · intro ℓ
    refine ⟨spike r x₀ x g ℓ,?_,rfl⟩
    unfold spike
    split
    · exact Subgroup.pow_mem _ hn _
    exact Subgroup.one_mem _
  intro ℓ k h
  have h₀ := h x₀ (Finset.mem_insert_self _ _)
  have hx (i : I) := h (x i) (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  by_cases htest : ∀ i, k (x i) = 0
  · simp [spike,h₀,hx,htest]
  simp [spike,hx,htest]

end OrderedPhases.Translation
