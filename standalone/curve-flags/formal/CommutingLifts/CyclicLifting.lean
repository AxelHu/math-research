module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# Solving nonlinear flag lifts by their graded differentials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cyclic

open Function

variable {ι K : Type*} [Field K] [LinearOrder ι] [WellFoundedLT ι]
variable {X Y : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

/-- The nonlinear part at a new drop uses only entries at smaller drops. -/
def Triangular (f : (∀ i, X i) → ∀ i, Y i) : Prop :=
  ∀ i x y, (∀ j, j < i → x j = y j) → f x i = f y i

/-- A triangular change of variables with identity linear terms.
This argument also applies to an infinite well-ordered set of levels. -/
theorem triangular_bijective (f : (∀ i, X i) → ∀ i, X i)
    (hf : Triangular f) : Bijective fun x i => x i + f x i := by
  constructor
  · intro x y h
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have e : x i + f x i = y i + f y i := congrFun h i
      rw [hf i x y ih] at e
      exact add_right_cancel e
  · intro y
    let step (i : ι) (p : ∀ j, j < i → X j) : X i :=
      y i - f (fun j => if h : j < i then p j h else 0) i
    let x : ∀ i, X i := wellFounded_lt.fix step
    refine ⟨x, ?_⟩
    funext i
    have e : x i = y i - f x i := by
      change wellFounded_lt.fix step i = _
      rw [WellFounded.fix_eq]
      unfold step
      congr 1
      apply hf
      intro j lt
      rw [dite_eq_left lt]
    exact (eq_sub_iff_add_eq.mp e)

/-- The simultaneous nonlinear zero fibre has the same parameters
as the product of the kernels of the leading differentials. -/
def liftParameters (D : ∀ i, X i →ₗ[K] Y i) (hd : ∀ i, Surjective (D i))
    (f : (∀ i, X i) → ∀ i, Y i) (hf : Triangular f) :
    {x : ∀ i, X i // ∀ i, D i (x i) + f x i = 0} ≃ ∀ i, LinearMap.ker (D i) := by
  classical
  let r := fun (i : ι) (y : Y i) => (hd i y).choose
  have hr (i : ι) (y : Y i) : D i (r i y) = y := (hd i y).choose_spec
  let g := fun (x : ∀ i, X i) (i : ι) => r i (f x i)
  have hg : Triangular g := by
    intro i x y h
    exact congrArg (r i) (hf i x y h)
  let e := Equiv.ofBijective _ (triangular_bijective g hg)
  have he (x : ∀ i, X i) (i : ι) : D i (e x i) = D i (x i) + f x i := by
    change D i (x i + r i (f x i)) = _
    rw [map_add, hr]
  refine (e.subtypeEquiv (p := fun x => ∀ i, D i (x i) + f x i = 0)
    (q := fun x => ∀ i, D i (x i) = 0) (fun x => ?_)).trans ?_
  · simp only [he]
  · exact
      { toFun := fun x i => ⟨x.val i, x.property i⟩
        invFun := fun v => ⟨fun i => (v i).val, fun i => (v i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

variable {G V : Type*} [AddCommGroup G] [Module K G] [AddCommGroup V] [Module K V]

/-- Discarding flag stabilizers still gives every forbidden component.
Only the spanning half of the chosen complement property is needed. -/
theorem projected_surjective (d : G →ₗ[K] V) (hd : Surjective d)
    (B S : Submodule K G) (W : Submodule K V) (hspan : B ⊔ S = ⊤)
    (hs : ∀ g ∈ S, d g ∈ W) :
    Surjective (W.mkQ.comp (d.comp B.subtype)) := by
  intro y
  obtain ⟨v, rfl⟩ := W.mkQ_surjective y
  obtain ⟨g, rfl⟩ := hd v
  have hg : g ∈ B ⊔ S := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨b, hb, s, hmem, rfl⟩ := Submodule.mem_sup.mp hg
  refine ⟨⟨b, hb⟩, ?_⟩
  change W.mkQ (d b) = W.mkQ (d (b + s))
  have hz : W.mkQ (d s) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hs s hmem)
  rw [map_add, map_add, hz, add_zero]

end Cyclic

end
end CommutingLifts
