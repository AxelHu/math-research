module

public import PricePolar.Product

/-! Generating powers by products of literal differences. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
variable {G H B : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]
variable {n d : ℕ}


theorem aug_ind {P : Table R G → Prop}
    (plus : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ (a : R) x, P x → P (a • x))
    (base : ∀ v, P (step R v)) {x} (hx : x ∈ aug R G) : P x := by
  suffices h : ∀ y : Table R G, P (y - push R (0 : G →+ G) y) by
    simpa [mem_aug.mp hx] using h x
  intro y
  induction y using table_ind with
  | point v => simpa only [push_pt,AddMonoidHom.zero_apply,pt_zero,step] using base v
  | add a b ha hb =>
    rw [map_add, add_sub_add_comm]
    exact plus _ _ ha hb
  | smul a y hy =>
    rw [push_scale,← smul_sub]
    exact scale _ _ hy

theorem power_ind (d : ℕ) {P : Table R G → Prop}
    (plus : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ (a : R) x, P x → P (a • x))
    (base : ∀ v : Fin (d+1) → G, P (∏ i, step R (v i)))
    {x} (hx : x ∈ aug R G ^ (d+1)) : P x := by
  induction d generalizing x P with
  | zero =>
    rw [zero_add,pow_one] at hx
    apply aug_ind plus scale _ hx
    intro v
    simpa [Fin.prod_univ_succ] using base (fun _ => v)
  | succ d ih =>
    rw [pow_succ'] at hx
    change x ∈ aug R G • (aug R G ^ (d+1)) at hx
    refine Submodule.smul_induction_on hx ?_ plus
    intro a ha b hb
    change P (a*b)
    refine aug_ind (P := fun t => P (t*b)) ?_ ?_ ?_ ha
    · intro i j hi hj
      rw [add_mul]
      exact plus _ _ hi hj
    · intro c i hi
      rw [smul_mul_assoc]
      exact scale _ _ hi
    · intro v
      refine ih (P := fun t => P (step R v * t)) ?_ ?_ ?_ hb
      · intro i j hi hj
        rw [mul_add]
        exact plus _ _ hi hj
      · intro c i hi
        rw [mul_smul_comm]
        exact scale _ _ hi
      · intro w
        simpa [Fin.prod_univ_succ] using base (Fin.cons v w)

theorem power_change {x : Table R G} (e : R →+* S)
    (hx : x ∈ aug R G ^ (d+1)) :
    mapRingHom G e x ∈ aug S G ^ (d+1) := by
  refine power_ind d (P := fun z => mapRingHom G e z ∈ aug S G ^ (d+1))
    ?_ ?_ ?_ hx
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b hb
    rw [scalar_change,smul_unit]
    exact Ideal.mul_mem_left _ _ hb
  · intro v
    simpa only [map_prod,step,pt,map_sub,map_one,mapRingHom_single] using
      steps_pow (R := S) v

end PhasePrices.Polar
