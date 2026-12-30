module

public import PriceRecordArity.Pair
public import PriceParityLink
public import PriceRectangle.Forcing

/-! One record absorbs all phases. Three distinct records identify
the two changes of alphabet in every mixed second difference, leaving
an ordinary single-copy comparison. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

universe u

variable {K : Type u} [Field K] {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
  {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {L : J → I → K} {f : Phase I X} {g : Phase I Y}

variable [Nonempty J]

theorem raw_of_affine (R : Type*) [Fintype R] [Nonempty R] (h : AffineEq L f g) :
    Raw R L f g := by
  obtain ⟨Q,b,he⟩ := h
  obtain ⟨t,ht⟩ := (cls_eq_iff _ _ _).mp he
  apply Corrects.raw (P := fun _ => Q) (b := b)
  refine ⟨0,fun j v => t j (∑ r, v r),fun x => ?_⟩
  have hsum : (∑ r, Q ∘ x r) = Q ∘ (∑ r, x r) := by
    funext i
    simp only [Function.comp_apply,Finset.sum_apply,map_sum]
  rw [hsum]
  have he := ht (∑ r, x r)
  simp only [map_sum] at he
  simp only [Pi.zero_apply,sum_const_zero,zero_add,observations]
  exact he

variable {P : R → (X ≃ₗ[K] Y)} {b : I → Y}

/-- Use the third slot to replace the second map by the first. The
surjectivity step is on routed words, not just on constant letters. -/
theorem Corrects.same (h : Corrects L f g P b) {i j k : R}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    Independent L f (translate g b) (P i).toLinearMap (P i).toLinearMap := by
  intro W _ _ x y
  let z := post (P k).symm.toLinearMap (post (P i).toLinearMap x)
  have he := (h.compare hkj z y).symm.trans (h.compare hki z y)
  unfold z at he
  rw [post_inverse] at he
  exact (h.compare hij x y).trans he

theorem Corrects.affine [FiniteDimensional K X] (h : Corrects L f g P b)
    (hd : ScalarDetection L) {i j k : R} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    cls L f = cls L (affine g (P i).toLinearMap b) := by
  apply hd.identify
  intro W _ _ x y
  rw [polar_chart]
  exact h.same hij hki hkj x y

theorem raw_three [Finite K] [FiniteDimensional K X] (n : Normalized L)
    {i j k : R} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    Raw R L f g ↔ AffineEq L f g := by
  have : Nonempty R := ⟨i⟩
  refine ⟨?_,raw_of_affine R⟩
  intro h
  obtain ⟨P,b,hP⟩ := h.affine n
  have hi : Function.Injective (LinearMap.pi (Parity.read (X := K) L)) :=
    fun _ _ he => n.separates (congrFun he)
  exact ⟨P i,b,hP.affine (field_detection hi) hij hki hkj⟩

theorem raw_many [Finite K] [FiniteDimensional K X] (n : Normalized L)
    {d : ℕ} (hd : 3 ≤ d) : Raw (Fin d) L f g ↔ AffineEq L f g :=
  raw_three n (i := ⟨0,by omega⟩) (j := ⟨1,by omega⟩) (k := ⟨2,by omega⟩)
    (by simp) (by simp) (by simp)

omit [Nonempty J] in
theorem raw_one (n : Normalized L) : Raw (Fin 1) L f g ↔ Nonempty (X ≃ₗ[K] Y) := by
  constructor
  · intro h
    obtain ⟨P,_,_⟩ := h.affine n
    exact ⟨P 0⟩
  · rintro ⟨Q⟩
    apply Corrects.raw (P := fun _ => Q) (b := 0)
    refine ⟨fun _ x => f x - g (Q ∘ x),0,fun x => ?_⟩
    simp

end PhasePrices.RecordArity
