module

public import PhaseRigidity.Tests

@[expose] public section

/-!
# Locality of a quadratic phase can be checked on its polarization

At two the diagonal of a polar form alone is insufficient. Instead we
integrate each *two-input* column test on the binary alphabet. This step
allows phases of order four.
-/

namespace PhaseRigidity

variable {A J X : Type*} [AddCommGroup A] [Fintype J] [AddCommGroup X]

theorem binary_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  have h : s.val = 0 ∨ s.val = 1 := by have := s.val_lt; omega
  rcases h with h | h
  · exact Or.inl ((ZMod.val_eq_zero s).mp h)
  right
  rw [← ZMod.natCast_zmod_val s,h,Nat.cast_one]

/-- Integrate a normalized two-input function on the binary alphabet. -/
theorem binary_integrate [IsDivisibleBy A ℕ] (h : ZMod 2 × ZMod 2 → A) :
    ∃ g : ZMod 2 → A, ∀ s t, polar g s t = h (s,t) - h (s,0) - h (0,t) + h (0,0) := by
  let a := h (1,1) - h (1,0) - h (0,1) + h (0,0)
  obtain ⟨b,hdiv⟩ := IsDivisibleBy.exists_div (-a) (show (2 : ℕ) ≠ 0 by decide)
  rw [two_smul] at hdiv
  refine ⟨fun t => if t = 0 then 0 else b, fun s t => ?_⟩
  rcases binary_cases s with rfl | rfl
  · simp [polar]
  rcases binary_cases t with rfl | rfl
  · simp [polar]
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  change polar _ 1 1 = a
  simp only [polar,htwo,ite_true,ite_eq_right one_ne_zero,zero_sub]
  rw [sub_eq_add_neg,← neg_add,hdiv,neg_neg]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) X]
variable {ι : ZMod p →+ A} {f : X → A} {B : X →ₗ[ZMod p] X →ₗ[ZMod p] ZMod p}

/-- A normalized phase with the indicated field-valued polarization.
Its values need not themselves lie in the image of `ι`. -/
def HasPolar (ι : ZMod p →+ A) (f : X → A) (B : X →ₗ[ZMod p] X →ₗ[ZMod p] ZMod p) : Prop :=
  ∀ x y, polar f x y = ι (B x y)

theorem HasPolar.zero (h : HasPolar ι f B) : f 0 = 0 :=
  polar_zero_origin (by rw [h]; simp)

theorem HasPolar.symm (h : HasPolar ι f B) (hi : Function.Injective ι) (x y : X) :
    B x y = B y x := hi (by rw [← h,← h,polar_symm])

/-- The underlying single-column maps. -/
def readout (L : J → X →ₗ[ZMod p] ZMod p) : J → X → ZMod p := fun j => L j

variable [IsDivisibleBy A ℕ]

theorem integrate_local (L : J → X →ₗ[ZMod p] ZMod p) (h : HasPolar ι f B)
    (hi : Function.Injective ι)
    (hl : Factors (pairs (readout L)) (fun t => polar f t.1 t.2)) :
    ∃ g : X → A, Factors (readout L) g ∧ ∀ x y, polar g x y = polar f x y := by
  obtain ⟨a,ha⟩ := hl
  by_cases htwo : (2 : ZMod p) = 0
  · have he : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_two,htwo]))
    subst p
    choose g hg using fun j => binary_integrate (a j)
    refine ⟨fun x => ∑ j, g j (L j x), ⟨g,fun _ => rfl⟩, fun x y => ?_⟩
    calc
      _ = ∑ j, polar (g j) (L j x) (L j y) := by
        simp only [polar,map_add,Finset.sum_sub_distrib]
      _ = polar f x y - polar f x 0 - polar f 0 y + polar f 0 0 := by
        have har (u v : X) : polar f u v = ∑ j, a j (pairs (readout L) j (u,v)) := ha (u,v)
        simp only [har]
        simp only [pairs,readout,map_zero,hg,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      _ = polar f x y := by simp [polar,h.zero]
  let u := (2 : ZMod p)⁻¹
  refine ⟨fun x => polar f (u • x) x, ⟨fun j s => a j (u*s,s),fun x => ?_⟩,fun x y => ?_⟩
  · simpa only [pairs,readout,map_smul,smul_eq_mul] using ha (u • x,x)
  change polar f (u • (x+y)) (x+y) - polar f (u • x) x - polar f (u • y) y = _
  have hp (x y : X) : polar f x y = ι (B x y) := h x y
  simp only [hp,← map_sub]
  apply congrArg ι
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_add,LinearMap.add_apply,h.symm hi y x]
  calc
    _ = (u*2) * B x y := by ring
    _ = B x y := by rw [inv_mul_cancel₀ htwo,one_mul]

theorem HasPolar.factors_iff (h : HasPolar ι f B) (hi : Function.Injective ι)
    (L : J → X →ₗ[ZMod p] ZMod p) (hs : Function.Injective (fun x j => L j x)) :
    Factors (readout L) f ↔ Factors (pairs (readout L)) (fun t => polar f t.1 t.2) := by
  refine ⟨fun hf => hf.polarize (fun j => map_add (L j)),fun hl => ?_⟩
  obtain ⟨g,hg,he⟩ := integrate_local L h hi hl
  have hfg : Factors (readout L) (fun x => f x - g x) :=
    Factors.of_additive (fun j => map_add (L j)) hs
      (fun x y => by rw [polar_sub,he,sub_self])
  exact (hfg.add hg).congr (fun x => sub_add_cancel _ _)

end PhaseRigidity
