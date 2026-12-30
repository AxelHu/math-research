module
public import PriceParity.Samples

@[expose] public section

/-!
# Convolution of actual pullback distributions

The hyperbolic contribution is an additive map of the second affine
sample once the first sample has been fixed. The zero first sample
gives the zero homomorphism.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {q a b c : Code K I} {s : Set (Vectors q)}

def sampleProduct (q a b : Code K I) (s : Set (Vectors q)) :
    Samples q (a.sum b) s ≃ Samples q a s × Samples q b s where
  toFun p :=
    (⟨((LinearMap.fst K a.space b.space).comp p.val.1,fun i => (p.val.2 i).1),
      fun x hx => congrArg Prod.fst (p.property x hx)⟩,
      ⟨((LinearMap.snd K a.space b.space).comp p.val.1,fun i => (p.val.2 i).2),
      fun x hx => congrArg Prod.snd (p.property x hx)⟩)
  invFun u :=
    ⟨(u.1.val.1.prod u.2.val.1,fun i => (u.1.val.2 i,u.2.val.2 i)),
      fun x hx => Prod.ext (u.1.property x hx) (u.2.property x hx)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sample_together (L : J → I → K) (p : Samples q a s) (r : Samples q b s) :
    sample L ((sampleProduct q a b s).symm (p,r)) = sample L p + sample L r :=
  val_together a.phase b.phase (sampleRoute L ((sampleProduct q a b s).symm (p,r)))

theorem distribution_mul (L : J → I → K) (q a b : Code K I) (s : Set (Vectors q))
    (k : Values L q.space → ℤ) :
    distribution L q (a.sum b) s k =
      ∑ p : Samples q a s, ∑ r : Samples q b s, k (sample L p + sample L r) := by
  unfold distribution
  rw [← Equiv.sum_comp (sampleProduct q a b s).symm,Fintype.sum_prod_type]
  simp only [sample_together]

def Code.plane (a : Code K I) : Code K I := ⟨a.space × a.space,Parity.plane a.phase⟩

def screen (ha : Quadratic L a.phase) (p : Samples q a s) :
    Samples q a s →+ Values L q.space :=
  AddMonoidHom.mk' (fun r => polar a.phase (sampleRoute L p) (sampleRoute L r)) (by
    intro r r'
    rw [route_add,(ha.central (sampleRoute L p)).split])

theorem screen_zero (ha : Quadratic L a.phase) (s : Set (Vectors q)) :
    screen ha (0 : Samples q a s) = 0 := by
  ext r
  change polar a.phase (sampleRoute L (0 : Samples q a s)) _ = 0
  rw [route_zero,polar_zero]

def planeProduct (q a : Code K I) (s : Set (Vectors q)) :
    Samples q a.plane s ≃ Samples q a s × Samples q a s := sampleProduct q a a s

lemma sample_plane (ha : Quadratic L a.phase) (p r : Samples q a s) :
    sample L ((planeProduct q a s).symm (p,r)) = screen ha p r :=
  plane_val a.phase (sampleRoute L ((planeProduct q a s).symm (p,r)))

theorem distribution_plane (ha : Quadratic L a.phase) (q b : Code K I) (s : Set (Vectors q))
    (k : Values L q.space → ℤ) :
    distribution L q (b.sum a.plane) s k =
      ∑ i : Samples q b s, ∑ p : Samples q a s, average (screen ha p) k (sample L i) := by
  rw [distribution_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (planeProduct q a s).symm,Fintype.sum_prod_type]
  simp only [sample_plane ha,average]

theorem distribution_cancel (ha : Quadratic L a.phase)
    (h : AffineEq L (b.sum a.plane).phase (c.sum a.plane).phase)
    (s : Set (Vectors q)) (k : Values L q.space → ℤ) :
    distribution L q b s k = distribution L q c s k := by
  refine compare_averages (screen ha) ⟨0,screen_zero ha s⟩ (sample L) (sample L) ?_ k
  intro j
  rw [← distribution_plane ha,← distribution_plane ha]
  exact distribution_affine h s j


end
end PhasePrices.Parity
