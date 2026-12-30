module

public import PricePolar.Regular

/-! Joint observations of the lifted cyclic factors share the same tail. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {d : ℕ}
variable [Module (ZMod p) G]


/-- The first slot carries all scalar coefficients. -/
def tailBox (d : ℕ) (w : Cyclic p) :=
  joined w (fun _ : Fin d => theta p)

theorem tail_add (u w : Cyclic p) :
    tailBox d (u+w) = tailBox d u + tailBox d w := by
  simp only [tailBox,joined_eq,map_add,add_mul]

theorem tail_smul (a : ℤ_[p]) (u : Cyclic p) :
    tailBox d (a • u) = a • tailBox d u := by
  simp only [tailBox,joined_eq,push_scale,smul_mul_assoc]

theorem zero_tail {w : Cyclic p} (hw : w ∈ aug ℤ_[p] (ZMod p))
    (h : polar ℤ_[p] (d+1) (tailBox d w) = 0) : tailBox d w = 0 := by
  rw [tailBox,polar_joined hw (fun _ => theta_mem),Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] at h
  have hh := theta_cancel_pow hw h
  simp only [hh,tailBox,joined_eq,map_zero,zero_mul]

def mark (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (v : G) :=
  push ℤ_[p] (ray (p := p) v) (theta p)

theorem mark_projection (L : G →ₗ[ZMod p] ZMod p) (v : G) :
    push ℤ_[p] L.toAddMonoidHom (mark p v) = tau p (L v) • theta p := by
  have hh : L.toAddMonoidHom.comp (ray (p := p) v) = ray (p := p) (L v) := by
    ext a
    simp
  rw [mark,push_push,hh,eigen]

theorem joined_projection (L : G →ₗ[ZMod p] ZMod p) (w : Table ℤ_[p] G) (v : Fin d → G) :
    push ℤ_[p] (axes (d+1) L.toAddMonoidHom) (joined w (fun i => mark p (v i))) =
      tailBox d ((∏ i, tau p (L (v i))) • push ℤ_[p] L.toAddMonoidHom w) := by
  simp only [tailBox,joined_eq,map_mul,map_prod,push_push,axes_slot]
  simp only [← push_push (slot (ZMod p) _) L.toAddMonoidHom,mark_projection,push_scale]
  simp only [Algebra.smul_def,Finset.prod_mul_distrib,map_prod]
  ring

def Liftable (d : ℕ) (x : Table ℤ_[p] G) : Prop :=
  ∃ z : Table ℤ_[p] (Fin (d+1) → G),
    polar ℤ_[p] (d+1) z = x ∧
    ∀ L : G →ₗ[ZMod p] ZMod p, ∃ w ∈ aug ℤ_[p] (ZMod p),
      push ℤ_[p] (axes (d+1) L.toAddMonoidHom) z = tailBox d w

theorem liftable_add {a b : Table ℤ_[p] G} (ha : Liftable d a) (hb : Liftable d b) :
    Liftable d (a+b) := by
  obtain ⟨u,rfl,hu⟩ := ha
  obtain ⟨v,rfl,hv⟩ := hb
  refine ⟨u+v,map_add _ _ _,fun L => ?_⟩
  obtain ⟨x,hx,ex⟩ := hu L
  obtain ⟨y,hy,ey⟩ := hv L
  exact ⟨x+y, add_mem hx hy,by rw [map_add,ex,ey,tail_add]⟩

end PhasePrices.Polar
