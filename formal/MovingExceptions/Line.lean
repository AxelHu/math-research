import MovingExceptions.Products
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The one-dimensional quotient in the pairing inequality.
The field rank is over K. Dimensions of the tested spaces are over F. -/

namespace MovingExceptions
open Module Submodule

variable {F K E Q : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup Q] [Module K Q] [Module F Q] [IsScalarTower F K Q]

theorem vector_product_bound
    (closed : ∀ a : K, IsIntegral F a → ∃ b : F, algebraMap F K b = a)
    (X : Submodule F K) (Y B : Submodule F Q)
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F B]
    (one : (1 : K) ∈ X) (hy : Y ≠ ⊥)
    (prod : ∀ x ∈ X, ∀ y ∈ Y, x • y ∈ B) :
    finrank F X + finrank F Y ≤ finrank F B + 1 := by
  obtain ⟨y,hym,hy0⟩ := exists_mem_ne_zero_of_ne_bot hy
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_ne_zero K hy0
  let f := φ.restrictScalars F
  have hX := (Submodule.ne_bot_iff X).mpr ⟨1, one, one_ne_zero⟩
  have hY : Y.map f ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨f y,mem_map.mpr ⟨y,hym,rfl⟩,hφ⟩
  have hprod : ∀ x ∈ X, ∀ t ∈ Y.map f, x * t ∈ B.map f := by
    intro x hx t ht
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ht
    exact mem_map.mpr ⟨x • z, prod x hx z hz, φ.map_smul x z⟩
  have hp := scalar_product_bound closed X (Y.map f) (B.map f) hX hY hprod
  have hle : Y ≤ B := fun z hz => by simpa using prod 1 one z hz
  have hk := finrank_mono (inf_le_inf_left f.ker hle)
  rw [inf_comm f.ker Y, inf_comm f.ker B] at hk
  have h₁ := finite_rank_nullity f B
  have h₂ := finite_rank_nullity f Y
  omega

variable [AddCommGroup E] [Module K E] [Module F E] [IsScalarTower F K E]
  [FiniteDimensional K E]

/-- No left or right radical on the two F-spaces. -/
structure Separates (C : Submodule F E) (T : Submodule F (E →ₗ[K] Q)) : Prop where
  left : ∀ x ∈ C, (∀ t ∈ T, t x = 0) → x = 0
  right : ∀ t ∈ T, (∀ x ∈ C, t x = 0) → t = 0

/-- In a one-dimensional field quotient, factor the evaluation pairing
as a scalar multiplication, keeping track of the two real dimensions. -/
theorem line_pairing
    (closed : ∀ a : K, IsIntegral F a → ∃ b : F, algebraMap F K b = a)
    (U V : Submodule K E) (huv : U ≤ V)
    (line : finrank K V = finrank K U + 1)
    (C : Submodule F E) (T : Submodule F (E →ₗ[K] Q)) (B : Submodule F Q)
    [FiniteDimensional F C] [FiniteDimensional F T] [FiniteDimensional F B]
    (sep : Separates C T) (carrier : ∀ x ∈ C, x ∈ V)
    (vanish : ∀ t ∈ T, ∀ x ∈ U, t x = 0)
    (image : ∀ t ∈ T, ∀ x ∈ C, t x ∈ B)
    (x : E) (hx : x ∈ C) (s : E →ₗ[K] Q) (hs : s ∈ T) (hne : s x ≠ 0) :
    finrank F C + finrank F T ≤ finrank F B + 1 := by
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_eq_one K hne
  let g := φ.comp s
  have hxg : g x = 1 := hφ
  have hk : U = V ⊓ g.ker := by
    have hlt : (V ⊓ g.ker : Submodule K E) < V := by
      refine lt_of_le_not_ge inf_le_left fun h => ?_
      have hz : g x = 0 := (h (carrier x hx)).2
      exact one_ne_zero (hxg.symm.trans hz)
    have hle : U ≤ V ⊓ g.ker := by
      intro y hy
      refine ⟨huv hy,LinearMap.mem_ker.mpr ?_⟩
      simp [g, vanish s hs y hy]
    apply eq_of_le_of_finrank_eq hle
    have hm := finrank_mono hle
    have hl := finrank_lt_finrank_of_lt hlt
    omega
  have fac (t) (ht : t ∈ T) (y) (hy : y ∈ C) : t y = g y • t x := by
    have hu : y - g y • x ∈ U := by
      rw [hk]
      refine ⟨V.sub_mem (carrier y hy) (V.smul_mem _ (carrier x hx)),LinearMap.mem_ker.mpr ?_⟩
      simp [hxg]
    simpa [sub_eq_zero] using vanish t ht _ hu
  let f := g.restrictScalars F
  let e : (E →ₗ[K] Q) →ₗ[F] Q := LinearMap.applyₗ' F x
  have hf : finrank F (C.map f) = finrank F C := by
    apply finite_injection
    intro y hy he
    change g y = 0 at he
    exact sep.left y hy fun t ht => by rw [fac t ht y hy, he, zero_smul]
  have he : finrank F (T.map e) = finrank F T := by
    apply finite_injection
    intro t ht ht0
    change t x = 0 at ht0
    exact sep.right t ht fun y hy => by rw [fac t ht y hy, ht0, smul_zero]
  rw [← hf, ← he]
  apply vector_product_bound closed
  · exact mem_map.mpr ⟨x,hx,hxg⟩
  · exact (Submodule.ne_bot_iff _).mpr ⟨s x,mem_map.mpr ⟨s,hs,rfl⟩,hne⟩
  · intro a ha b hb
    obtain ⟨y,hy,rfl⟩ := mem_map.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hb
    change g y • t x ∈ B
    rw [← fac t ht y hy]
    exact image t ht y hy

end MovingExceptions
