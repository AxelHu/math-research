module
public import ChainComparison.Coordinates

/-!
# Digit lifts for arbitrary rectangular linear maps
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]

abbrev Mat (R I J : Type*) [CommRing R] := (I → R) →ₗ[R] (J → R)

def Sends (f : Mat k I J) (U : Set I) (V : Set J) : Prop :=
  ∀ x ∈ coord k U, f x ∈ coord k V

/-- A lift with no spurious entries outside a prescribed support. -/
structure Digit (D : RingData R k) (f : Mat k I J) (F : Mat R I J) : Prop where
  res : ∀ x, bar D (F x) = f (bar D x)
  zeros : ∀ {U V}, Sends f U V → ∀ x ∈ coord R U, F x ∈ coord R V

variable (D : RingData R k)

lemma section_zero : ∃ s : k → R, s 0 = 0 ∧ ∀ a, D.red (s a) = a := by
  classical
  choose r hr using D.onto
  refine ⟨fun a => if a = 0 then 0 else r a,by simp,?_⟩
  intro a
  by_cases h : a = 0 <;> simp [h,hr]

section
open Matrix LinearMap

variable [Fintype I]

lemma digit_exists (f : Mat k I J) : ∃ F, Digit D f F := by
  classical
  obtain ⟨s,hs,hr⟩ := section_zero D
  let M := (LinearMap.toMatrix' f).map s
  have hm : M.map D.red = LinearMap.toMatrix' f := by
    ext i j
    simp [M,hr]
  refine ⟨M.mulVecLin, ?_, ?_⟩
  · intro x
    have h : bar D (M.mulVecLin x) = (M.map D.red).mulVecLin (bar D x) :=
      funext (D.red.map_mulVec M x)
    rw [h,hm,LinearMap.mulVecLin_toMatrix']
  · intro U V hv x hx i hi
    change (∑ j, M i j * x j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ U
    · have hu : Pi.single j (1 : k) ∈ coord k U := by
        intro j' hj'
        exact Pi.single_eq_of_ne (by rintro rfl; exact hj' hj) _
      have hz := hv _ hu i hi
      simp [M,LinearMap.toMatrix'_apply,hz,hs]
    · rw [hx j hj,mul_zero]

lemma digit_decompose (F : Mat R I J) :
    ∃ (f : Mat k I J) (G H : Mat R I J), Digit D f G ∧ F = G + D.π • H := by
  classical
  let f := ((LinearMap.toMatrix' F).map D.red).mulVecLin
  obtain ⟨G,hg⟩ := digit_exists D f
  have hz (x : I → R) : bar D ((F-G) x) = 0 := by
    have h : bar D (F x) = f (bar D x) := by
      unfold f
      have he := funext (D.red.map_mulVec (LinearMap.toMatrix' F) x)
      change bar D ((LinearMap.toMatrix' F).mulVecLin x) = _ at he
      rwa [LinearMap.mulVecLin_toMatrix'] at he
    rw [LinearMap.sub_apply,bar_sub,h,hg.res,sub_self]
  choose r hr using fun i => (bar_ker D).mp (hz (Pi.basisFun R I i))
  let H := (Pi.basisFun R I).constr R r
  refine ⟨f,G,H,hg,?_⟩
  have he : F - G = D.π • H := by
    apply (Pi.basisFun R I).ext
    intro i
    rw [hr,LinearMap.smul_apply]
    unfold H
    rw [Module.Basis.constr_basis]
  rw [← he,add_sub_cancel]
end

def assemble (F G H : Mat R I J) : Mat R I J := F + D.π • G + D.π ^ 2 • H

lemma assemble_apply (F G H : Mat R I J) (x : I → R) :
    assemble D F G H x = pack D (F x) (G x) (H x) := rfl

lemma pack_of_pack (F G H : Mat R I J) (a b c : I → R) :
    assemble D F G H (pack D a b c) =
    pack D (F a) (G a + F b) (H a + G b + F c) := by
  rw [pack, map_add, map_add, map_smul, map_smul,
    assemble_apply,assemble_apply,assemble_apply,pi_pack]
  have he : D.π ^ 2 • pack D (F c) (G c) (H c) = D.π ^ 2 • F c :=
    (soc_smul D).mpr (bar_pack D _ _ _)
  rw [he]
  simp only [pack,smul_add]
  abel

theorem three_digits [Fintype I] (A : Mat R I J) :
    ∃ (f g h : Mat k I J) (F G H : Mat R I J),
    Digit D f F ∧ Digit D g G ∧ Digit D h H ∧ A = assemble D F G H := by
  obtain ⟨f,F,X,hf,h₁⟩ := digit_decompose D A
  obtain ⟨g,G,Y,hg,h₂⟩ := digit_decompose D X
  obtain ⟨h,H,Z,hh,h₃⟩ := digit_decompose D Y
  refine ⟨f,g,h,F,G,H,hf,hg,hh,?_⟩
  rw [h₁,h₂,h₃,smul_add,smul_smul,← sq,smul_add,smul_smul,
    ← pow_succ,D.cube,zero_smul,add_zero,assemble,add_assoc]

end Triple

end
end PhasePrices.ChainComparison
