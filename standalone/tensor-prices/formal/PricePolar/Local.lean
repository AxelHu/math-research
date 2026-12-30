module

public import PricePolar.Tail

/-! Splitting mixed differences while preserving all joint scalar observations. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {d : ℕ}
variable [Module (ZMod p) G]


theorem liftable_scale (c : ℤ_[p]) {x : Table ℤ_[p] G} (h : Liftable d x) :
    Liftable d (c • x) := by
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨c • z,polar_scale _ _,fun L => ?_⟩
  obtain ⟨u,hu,e⟩ := hz L
  refine ⟨c • u,?_,by rw [push_scale,e,tail_smul]⟩
  rw [smul_unit]
  exact Ideal.mul_mem_left _ _ hu

theorem liftable_product (x : Fin (d+1) → G) :
    Liftable d (∏ i, step ℤ_[p] (x i)) := by
  let v : Fin d → G := fun i => x i.succ
  let w : Table ℤ_[p] G := step ℤ_[p] (x 0) *
    ∏ i, push ℤ_[p] (ray (p := p) (v i)) (reciprocal p)
  have hw : w ∈ aug ℤ_[p] G := (aug _ _).mul_mem_right _ (step_mem _)
  have hz (i) : mark p (v i) ∈ aug ℤ_[p] G := push_aug _ theta_mem
  refine ⟨joined w (fun i => mark p (v i)),?_,fun L => ?_⟩
  · rw [polar_joined hw hz, Fin.prod_univ_succ]
    unfold w
    rw [mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (step_factor (p := p) (v i)).symm
  · refine ⟨_,?_,joined_projection L w v⟩
    rw [smul_unit]
    exact Ideal.mul_mem_left _ _ (push_aug _ hw)

theorem local_split {x : Table ℤ_[p] G} (hx : x ∈ aug ℤ_[p] G ^ (d+1)) :
    ∃ z : Table ℤ_[p] (Fin (d+1) → G), polar ℤ_[p] (d+1) z = x ∧
      ∀ L : G →ₗ[ZMod p] ZMod p, push ℤ_[p] L.toAddMonoidHom x = 0 →
        push ℤ_[p] (axes (d+1) L.toAddMonoidHom) z = 0 := by
  have h : Liftable d x :=
    power_ind d (P := Liftable d) (fun _ _ => liftable_add) (fun c _ => liftable_scale c)
      liftable_product hx
  obtain ⟨z,hz,hy⟩ := h
  refine ⟨z,hz,fun L hL => ?_⟩
  obtain ⟨w,hw,e⟩ := hy L
  rw [e]
  apply zero_tail hw
  rw [← e,← polar_push,hz,hL]

end PhasePrices.Polar
