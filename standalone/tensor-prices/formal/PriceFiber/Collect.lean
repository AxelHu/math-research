module

public import PriceFiber.Rays

/-! Collecting a span by a finite set of weights. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {I R V : Type*} [AddCommMonoid I] [CommRing R] [AddCommGroup V]
variable {m n r : ℕ}
variable {T : Type*}


namespace Products
variable (A : Products R V I) (tag : I → T) {x : Table R V} {t : T}

def part (n : ℕ) (t : T) : Submodule R (Table R V) :=
  Submodule.span R {z | ∃ i, n ≤ A.degree i ∧ A.holds i z ∧ tag i = t}

theorem collect [Fintype T] (h : x ∈ A.span n) :
    ∃ u : T → Table R V, (∑ t, u t) = x ∧ ∀ t, u t ∈ A.part tag n t := by
  classical
  induction h using Submodule.span_induction with
  | zero => exact ⟨0,by simp,by simp⟩
  | mem x h =>
    obtain ⟨i,hi,hx⟩ := h
    refine ⟨fun t => if tag i = t then x else 0,by simp,fun t => ?_⟩
    dsimp only
    split
    · exact Submodule.subset_span ⟨i,hi,hx,by assumption⟩
    · exact zero_mem _
  | add _ _ _ _ hu hv =>
    obtain ⟨u,rfl,hu⟩ := hu
    obtain ⟨v,rfl,hv⟩ := hv
    exact ⟨fun t => u t + v t,sum_add_distrib,fun t => add_mem (hu t) (hv t)⟩
  | smul c _ _ hw =>
    obtain ⟨u,rfl,hu⟩ := hw
    exact ⟨fun t => c • u t,(Finset.smul_sum ..).symm,
      fun t => Submodule.smul_mem _ _ (hu t)⟩

theorem by_part {P : Table R V → Prop}
    (gen : ∀ i, n ≤ A.degree i → tag i = t → ∀ z, A.holds i z → P z)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ (c : R) x, P x → P (c • x))
    (h : x ∈ A.part tag n t) : P x := by
  induction h using Submodule.span_induction with
  | zero => exact zero
  | add x y _ _ h g => exact add x y h g
  | smul c x _ h => exact scale c x h
  | mem z h =>
    obtain ⟨i,hi,hz,he⟩ := h
    exact gen i hi he z hz

theorem all_high (ha : ∀ i z, A.holds i z → z ∈ aug R V ^ A.degree i)
    (h : x ∈ A.part tag n t)
    (ht : ∀ i, n ≤ A.degree i → tag i = t → r ≤ A.degree i) : x ∈ aug R V ^ r := by
  exact A.by_part tag (P := fun y => y ∈ aug R V ^ r)
    (fun i hi he z hz => Ideal.pow_le_pow_right (ht i hi he) (ha i z hz))
    (zero_mem _) (fun _ _ => add_mem) (fun c _ => Submodule.smul_of_tower_mem _ c) h

end Products

end PhasePrices.Fiber
