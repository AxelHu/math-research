import CutOverlaps.PlaceSelectActionScalar

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

variable {Ω : Set ℂ} {M N : Mat} {u w : Function.End Ω} {x : ℂ}

structure Lift (M : Mat) (u : Function.End Ω) : Prop where
  one : M.det = 1
  sends : ∀ z : Ω, Sends M z (u z)

theorem Lift.mul (p : Lift M u) (q : Lift N w) : Lift (M*N) (u*w) where
  one := by rw [det_mul,p.one,q.one,one_mul]
  sends z := (p.sends (w z)).mul (q.sends z)

theorem Lift.identity : Lift 1 (1 : Function.End Ω) :=
  ⟨det_one,fun _ => Sends.one _⟩

theorem Lift.action (p : Lift M u) (q : Lift M w) : u = w := by
  funext z
  exact Subtype.ext ((p.sends z).unique (q.sends z))

theorem Lift.agree (p : Lift M u) (q : Lift N u) (h : Ω.Infinite) : Same M N :=
  same h p.one q.one fun z hz => ⟨_,p.sends ⟨z,hz⟩,q.sends ⟨z,hz⟩⟩

theorem Lift.product {ι : Type*} {X : ι → Mat} {U : ι → Function.End Ω}
    (p : ∀ i, Lift (X i) (U i)) (l : List ι) : Lift (l.map X).prod (l.map U).prod := by
  induction l with
  | nil => exact Lift.identity
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact (p i).mul ih

theorem Lift.array {n : ℕ} {X : Fin n → Mat} {U : Fin n → Function.End Ω}
    (p : ∀ i, Lift (X i) (U i)) : Lift (List.ofFn X).prod (List.ofFn U).prod := by
  simpa only [List.map_ofFn,Function.comp_id] using Lift.product p (List.ofFn id)

def Irreducible (G : Finset Mat) : Prop :=
  ¬ ∃ z : Vec, z ≠ 0 ∧ ∀ X ∈ G, ∃ a : ℂ, X.mulVec z = a • z

/-- A finite list of projective letters. A common eigenline at
infinity is included in the alternative excluded by Irreducible. -/
def Match (G : Finset Mat) (D : Finset (Function.End Ω)) : Prop :=
  (∀ M ∈ G, ∃ u ∈ D, Lift M u) ∧ (∀ u ∈ D, ∃ M ∈ G, Lift M u)

theorem Match.mul {G H : Finset Mat} {D E : Finset (Function.End Ω)}
    (x : Match G D) (y : Match H E) : Match (G*H) (D*E) := by
  constructor
  · intro T hT
    obtain ⟨A,a,B,b,rfl⟩ := Finset.mem_mul.mp hT
    obtain ⟨u,hu,m⟩ := x.1 A a
    obtain ⟨v,hv,n⟩ := y.1 B b
    exact ⟨_,Finset.mul_mem_mul hu hv,m.mul n⟩
  intro w hw
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hw
  obtain ⟨A,a,m⟩ := x.2 u hu
  obtain ⟨B,b,n⟩ := y.2 v hv
  exact ⟨_,Finset.mul_mem_mul a b,m.mul n⟩

theorem Match.layers {G : Finset Mat} {D : Finset (Function.End Ω)}
    (x : Match G D) (n : ℕ) : Match (Twist.Layer G n) (D^n) := by
  induction n with
  | zero =>
    simp only [Twist.Layer,pow_zero,Match,Finset.mem_one]
    exact ⟨by rintro _ rfl;exact ⟨_,rfl,Lift.identity⟩,
      by rintro _ rfl; exact ⟨_,rfl,Lift.identity⟩⟩
  | succ n ih =>
    rw [Twist.Layer,pow_succ,pow_succ]
    exact ih.mul x

end Projective

end CutOverlaps.PlaceSelect
