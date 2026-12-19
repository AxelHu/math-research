import MovingExceptions.Pairing
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Tangent-space accounting. The variation is defined only on J.
The pairing sees the quotient by the stationary part of the scalar
family. In particular the two codimensions are not added independently. -/
namespace MovingExceptions
open Module Submodule

variable {F K E Q W ι : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup Q] [Module K Q] [Module F Q] [IsScalarTower F K Q]
  [AddCommGroup E] [Module K E] [Module F E] [IsScalarTower F K E]
  [FiniteDimensional K E] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [Fintype ι]

/-- The kernel consists of tuples with each coordinate in Z. -/
theorem coordinate_kernel_bound {M : Type*} [AddCommGroup M] [Module F M]
    (J : Submodule F (ι → W)) (Z : Submodule F W) (f : J →ₗ[F] M)
    (hz : ∀ b : J, f b = 0 → ∀ i, b.val i ∈ Z) :
    finrank F f.ker ≤ Fintype.card ι * finrank F Z := by
  let lift : f.ker →ₗ[F] (ι → Z) := {
    toFun := fun x i => ⟨x.val.val i,hz x.val x.property i⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hi : Function.Injective lift := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    ext i
    exact congrArg Subtype.val (congrFun h i)
  simpa [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hi

/-- Z is the preimage of the row space V, and Z₀ its stationary part,
the preimage of U. The three inputs about the variation are its kernel
test, the common annihilator on Z and membership in the output space B. -/
theorem variation_count
    (closed : ∀ a : K, IsIntegral F a → ∃ b : F, algebraMap F K b = a)
    (B : Submodule F Q) [FiniteDimensional F B]
    (U V : Submodule K E) (huv : U ≤ V)
    (D : W →ₗ[F] E) (Z Z₀ : Submodule F W)
    (hZ : ∀ x, x ∈ Z ↔ D x ∈ V) (hZ₀ : ∀ x, x ∈ Z₀ ↔ D x ∈ U)
    (J : Submodule F (ι → W)) (f : J →ₗ[F] (E →ₗ[K] Q))
    (hz : ∀ b : J, f b = 0 → ∀ i, b.val i ∈ Z)
    (common : ∀ x ∈ V, x ∈ U ↔ ∀ b : J, f b x = 0)
    (right : ∀ b : J, (∀ x ∈ Z, f b (D x) = 0) → f b = 0)
    (image : ∀ b : J, ∀ x ∈ Z, f b (D x) ∈ B) :
    finrank F J + finrank F Z ≤
      Fintype.card ι * finrank F Z +
      (finrank K V - finrank K U) * (finrank F B + 1) + finrank F Z₀ := by
  have sub : Z₀ ≤ Z := fun x hx => (hZ x).mpr (huv ((hZ₀ x).mp hx))
  obtain ⟨Y,hd,hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq sub
  have hY : Y ≤ Z := le_sup_right.trans_eq hs
  let C := Y.map D
  have hinj : finrank F C = finrank F Y := by
    apply finite_injection
    intro x hx he
    apply disjoint_def.mp hd x _ hx
    exact (hZ₀ x).mpr (by rw [he]; exact U.zero_mem)
  have hsep : Separates C f.range := by
    constructor
    · intro y hy hh
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      have hu := (common (D x) ((hZ x).mp (hY hx))).mpr
        (fun b => hh (f b) ⟨b,rfl⟩)
      rw [disjoint_def.mp hd x ((hZ₀ x).mpr hu) hx,map_zero]
    · intro t ht hh
      obtain ⟨b,rfl⟩ := ht
      apply right b
      intro x hx
      rw [← hs] at hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx
      have hzero := (common (D u) ((hZ u).mp (sub hu))).mp ((hZ₀ u).mp hu) b
      rw [map_add, map_add, hzero, hh (D v) (mem_map.mpr ⟨v,hv,rfl⟩), add_zero]
  have hv : ∀ y ∈ C, y ∈ V := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (hZ x).mp (hY hx)
  have ha : ∀ t ∈ f.range, ∀ x ∈ U, t x = 0 := by
    rintro t ⟨b,rfl⟩ x hx
    exact (common x (huv hx)).mp hx b
  have hb : ∀ t ∈ f.range, ∀ y ∈ C, t y ∈ B := by
    rintro t ⟨b,rfl⟩ y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact image b x (hY hx)
  have hp := pairing_bound closed B U V huv C f.range hsep hv ha hb
  have hk := coordinate_kernel_bound J Z f hz
  have hr := f.finrank_range_add_finrank_ker
  have hsplit := complement_rank Z₀ Y Z hd hs
  omega

end MovingExceptions
