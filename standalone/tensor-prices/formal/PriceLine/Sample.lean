module

public import PriceLine.Hidden
public import PriceLine.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Five samples certify intersecting supports

The product of two quadratic readings has degree at most four. Five
distinct zeros force all its coefficients to vanish. This connects
the special family to the rank calculation without assuming pairwise
intersection as a separate code property.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Matrix

theorem Weyl.Phases.standard (p : ℕ) [Fact p.Prime] :
    Weyl.Phases (ZMod.stdAddChar : ZMod p → ℂ) where
  unit t := Circle.norm_coe (ZMod.toCircle t)
  add := AddChar.map_add_eq_mul _

variable {K : Type*} [Field K]

theorem readings_meet {r : Fin 5 → K} (hr : Function.Injective r)
    {x y z a b c : K} (hf : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hg : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    ∃ i, reading (r i) x y z ≠ 0 ∧ reading (r i) a b c ≠ 0 := by
  let u : Fin 5 → K :=
    ![x*a,x*b+y*a,x*c+y*b+z*a,y*c+z*b,z*c]
  have he (i : Fin 5) :
      (vandermonde r).mulVec u i = reading (r i) x y z * reading (r i) a b c := by
    simp [mulVec,dotProduct,vandermonde_apply,Fin.sum_univ_five,u,reading]
    ring
  by_contra hn
  have hv : (vandermonde r).mulVec u = 0 := by
    funext i
    rw [he]
    by_cases h : reading (r i) x y z = 0
    · exact mul_eq_zero_of_left h _
    exact mul_eq_zero_of_right _ (Classical.byContradiction fun h' => hn ⟨i,h,h'⟩)
  have hM := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hr)
  have hu := congrArg ((vandermonde r)⁻¹.mulVec) hv
  rw [mulVec_mulVec,nonsing_inv_mul _ hM,one_mulVec,mulVec_zero] at hu
  have h₀ : x*a = 0 := congrFun hu 0
  have h₁ : x*b+y*a = 0 := congrFun hu 1
  have h₂ : x*c+y*b+z*a = 0 := congrFun hu 2
  have h₃ : y*c+z*b = 0 := congrFun hu 3
  have h₄ : z*c = 0 := congrFun hu 4
  apply hg
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := fun h => hf ⟨hx,hy,h⟩
      simp only [hx,hy,zero_mul,zero_add] at h₂ h₃
      exact ⟨(mul_eq_zero.mp h₂).resolve_left hz,(mul_eq_zero.mp h₃).resolve_left hz,
        (mul_eq_zero.mp h₄).resolve_left hz⟩
    have ha : a = 0 := (mul_eq_zero.mp (show y*a = 0 by simpa [hx] using h₁)).resolve_left hy
    have hb : b = 0 := (mul_eq_zero.mp (show y*b = 0 by simpa [hx,ha] using h₂)).resolve_left hy
    exact ⟨ha,hb,(mul_eq_zero.mp (show y*c = 0 by simpa [hb] using h₃)).resolve_left hy⟩
  have ha := (mul_eq_zero.mp h₀).resolve_left hx
  have hb : b = 0 := (mul_eq_zero.mp (show x*b = 0 by simpa [ha] using h₁)).resolve_left hx
  exact ⟨ha,hb,(mul_eq_zero.mp (show x*c = 0 by simpa [ha,hb] using h₂)).resolve_left hx⟩

variable {C : Type*} [Group C] {n : ℕ} {A : Fin n → Type*} [∀ i, Group (A i)]
variable {l : ∀ i, C →* A i}

theorem sampled_intersection {r : Fin 5 → K} (hr : Function.Injective r)
    (site : Fin 5 → Fin n) (x y z : C → K)
    (hn : ∀ c, x c = 0 → y c = 0 → z c = 0 → c = 1)
    (hl : ∀ c i, l (site i) c = 1 → reading (r i) (x c) (y c) (z c) = 0) :
    Intersecting l := by
  intro u v hu hv
  obtain ⟨i,h₁,h₂⟩ := readings_meet (x := x u) (y := y u) (z := z u)
    (a := x v) (b := y v) (c := z v) hr
    (fun he => hu (hn _ he.1 he.2.1 he.2.2)) (fun he => hv (hn _ he.1 he.2.1 he.2.2))
  exact ⟨site i,mt (hl u i) h₁,mt (hl v i) h₂⟩

theorem Intersecting.separates (h : Intersecting l) : Separates l := by
  intro x y he
  by_contra hn
  have hu := mt inv_mul_eq_one.mp hn
  obtain ⟨i,hi,_⟩ := h _ _ hu hu
  exact hi (by rw [map_mul,map_inv,he i,inv_mul_cancel])

end PhasePrices.Line
