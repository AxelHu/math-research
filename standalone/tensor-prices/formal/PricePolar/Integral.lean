module

public import PricePolar.Descent
public import Mathlib.FieldTheory.Finiteness

/-! Integral splitting theorem for every positive order and every finite family of scalar observations. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type*} {d : ℕ}


theorem correction_table [Fintype G] [Nonempty ι] (L : ι → G →+ H)
    {y : Table ℤ G} (h : ∀ i, push ℤ (L i) y = 0) :
    ∃ z : Table ℤ (Fin (d+1) → G),
      (∀ i, push ℤ (axes (d+1) (L i)) z = 0) ∧
       polar ℤ (d+1) z = (Fintype.card G ^ d) • y := by
  have hy : y ∈ aug ℤ G := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [mem_aug, show (0 : G →+ G) = (0 : H →+ G).comp (L i) by ext; simp,
      ← push_push,h,map_zero]
  refine ⟨joined y (fun _ : Fin d => weight ℤ G),?_,?_⟩
  · intro i
    rw [joined_eq,map_mul,push_push,axes_slot,← push_push,h,map_zero,zero_mul]
  · rw [polar_joined hy (fun _ => weight_aug),Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,mul_weight hy]

variable [Fintype ι] [Nonempty ι] [Fintype G] [Module (ZMod p) G]

theorem integral_split (L : ι → G →ₗ[ZMod p] ZMod p)
    {x : Table ℤ G} (hdeg : x ∈ aug ℤ G ^ (d+1))
    (h : ∀ i, push ℤ (L i).toAddMonoidHom x = 0) :
    ∃ z : Table ℤ (Fin (d+1) → G),
      (∀ i, push ℤ (axes (d+1) (L i).toAddMonoidHom) z = 0) ∧
      polar ℤ (d+1) z = x := by
  obtain ⟨z,hz,hL⟩ := local_split (power_change (Int.castRingHom ℤ_[p]) hdeg)
  let r := Module.finrank (ZMod p) G * d
  have hcard : Fintype.card G ^ d = p^r := by
    rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card,← pow_mul]
  obtain ⟨u,hu,v,hv⟩ := approximate_split
    (fun i => axes (d+1) (L i).toAddMonoidHom) r x z hz (fun i =>
      hL (L i) (by rw [← push_change,h,map_zero]))

  have h' (i : ι) : push ℤ (L i).toAddMonoidHom v = 0 := by
    have hs : (p^r : ℕ) • push ℤ (L i).toAddMonoidHom v = 0 := by
      rw [← map_nsmul,← hv,map_sub,h,polar_push,hu,map_zero,sub_zero]
    exact (smul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨w,hw,he⟩ := correction_table (d := d) (fun i => (L i).toAddMonoidHom) h'
  refine ⟨w+u,fun i => ?_,?_⟩
  · rw [map_add,hw,hu,zero_add]
  · rw [map_add,he,hcard,← hv,sub_add_cancel]

theorem split_iff (L : ι → G →ₗ[ZMod p] ZMod p) (x : Table ℤ G) :
    (∃ z : Table ℤ (Fin (d+1) → G),
      (∀ i, push ℤ (axes (d+1) (L i).toAddMonoidHom) z = 0) ∧
       polar ℤ (d+1) z = x) ↔
    x ∈ aug ℤ G ^ (d+1) ∧ ∀ i, push ℤ (L i).toAddMonoidHom x = 0 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨polar_mem z,fun i => by rw [polar_push,hz,map_zero]⟩
  · exact fun ⟨hd,h⟩ => integral_split L hd h

end PhasePrices.Polar
