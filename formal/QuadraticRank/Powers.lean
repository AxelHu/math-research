import QuadraticRank.Pencil

/-! Propagation of the pencil obstruction through every power of the
pivot endomorphism.  Each stage uses the very same sample set. -/
noncomputable section
namespace QuadraticRank.Pencil

open Module
variable {K U X Y : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]

omit [FiniteDimensional K U] in
private theorem next_column {S : Finset K} (E : End K U) (b : U) (C : U →ₗ[K] Y)
    (h : ∀ x ∈ S, ∃ u : U, ∃ t : K, (u,t) ≠ 0 ∧
      x • u + E u + t • b = 0 ∧ C u = 0) :
    ∀ x ∈ S, ∃ u : U, ∃ t : K, (u,t) ≠ 0 ∧
      x • u + E u + t • b = 0 ∧ (C.comp E) u + t • C b = 0 := by
  intro x hx
  obtain ⟨u,t,hne,he,hc⟩ := h x hx
  refine ⟨u,t,hne,he,?_⟩
  simpa only [map_add,map_smul,hc,smul_zero,zero_add,map_zero,
    LinearMap.comp_apply] using congrArg C he

theorem propagate {S : Finset K} (many : finrank K U < S.card)
    (E : End K U) (b : U) (C : U →ₗ[K] Y)
    (h : ∀ x ∈ S, ∃ u : U, ∃ t : K, (u,t) ≠ 0 ∧
      x • u + E u + t • b = 0 ∧ C u = 0) (n : ℕ) :
    C ((E^n) b) = 0 := by
  induction n generalizing C with
  | zero => exact vanish many E b (C.comp E) (C b) (next_column E b C h)
  | succ n ih =>
    rw [pow_succ']
    apply ih (C.comp E)
    have step := next_column E b C h
    have hb := vanish many E b (C.comp E) (C b) step
    simpa only [hb,smul_zero,add_zero] using step

/-- Testing rank at dim U + 1 distinct scalars forces D and every
Markov parameter C E^n F to vanish. Neither genericity of the
samples nor invertibility of the sampled pivots is required. -/
theorem finite_test {S : Finset K} (many : finrank K U < S.card)
    (E : End K U) (F : X →ₗ[K] U) (C : U →ₗ[K] Y) (D : X →ₗ[K] Y)
    (h : ∀ x ∈ S, finrank K (block E F C D x).range ≤ finrank K U) :
    D = 0 ∧ ∀ n : ℕ, ∀ v : X, C ((E^n) (F v)) = 0 := by
  have hd : D = 0 := by
    ext v
    exact vanish many E (F v) C (D v) (fun x hx => relation E F C D x v (h x hx))
  refine ⟨hd,fun n v => propagate many E (F v) C ?_ n⟩
  intro x hx
  obtain ⟨u,t,hne,he,hc⟩ := relation E F C D x v (h x hx)
  exact ⟨u,t,hne,he,by simpa [hd] using hc⟩

end QuadraticRank.Pencil
