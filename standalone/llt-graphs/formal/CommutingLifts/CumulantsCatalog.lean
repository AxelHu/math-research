module
public import CommutingLifts.CumulantsFrequencies
public import CommutingLifts.CumulantsOrbit

/-!
# Joint orbits of signed permutation modules are exactly the tables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable {V I : Type*} [Fintype V]

open Virtual
variable {p q : Perm (Fin n) → Prop}

abbrev Labelings (V : Type*) [Fintype V] (a : Fin n → ℕ) (σ : Perm (Fin n)) :=
  {w : V → Fin n // Fits a σ (freq w)}

abbrev Signed (V : Type*) [Fintype V] (a : Fin n → ℕ) (p : Perm (Fin n) → Prop) :=
  (σ : {σ // p σ}) × Labelings V a σ.val

abbrev Catalog (a : Fin n → ℕ) (p q : Perm (Fin n) → Prop) :=
  (τ : {τ // q τ}) × (σ : {σ // p σ}) × Table a σ.val τ.val

def action (V : Type*) [Fintype V] (a : Fin n → ℕ) (p : Perm (Fin n) → Prop) :
    RightSet (Perm V) (Signed V a p) where
  act x g := ⟨x.1,x.2.val ∘ g,by rw [freq_perm]; exact x.2.property⟩
  one _ := rfl
  mul _ _ _ := rfl

theorem signed_ext {x y : Signed V a p} (e : x.1 = y.1) (h : x.2.val = y.2.val) :
    x = y := by
  obtain ⟨σ,u⟩ := x
  obtain ⟨ρ,v⟩ := y
  change σ = ρ at e
  subst ρ
  exact congrArg (Sigma.mk σ) (Subtype.ext h)

def joint (x : Signed V a p) (y : Signed V a q) : Catalog a p q :=
  ⟨y.1,x.1,(fun i j => freq (fun v => (x.2.val v,y.2.val v)) (i,j)),
    (by
      intro i
      dsimp only
      rw [paired]
      exact x.2.property i),
    (by
      intro j
      dsimp only
      rw [paired']
      exact y.2.property j)⟩

theorem joint_act (x : Signed V a p) (y : Signed V a q) (g : Perm V) :
    joint ((action V a p).act x g) ((action V a q).act y g) = joint x y := by
  refine congrArg (Sigma.mk y.1) (congrArg (Sigma.mk x.1) (Table.ext fun i j => ?_))
  exact congrFun (freq_perm (fun v => (x.2.val v,y.2.val v)) g) (i,j)

theorem joint_same (x : Signed V a p) (y : Signed V a q)
    (x' : Signed V a p) (y' : Signed V a q) (h : joint x y = joint x' y') :
    ∃ g, (action V a p).act x g = x' ∧ (action V a q).act y g = y' := by
  have hf : freq (fun v => (x.2.val v,y.2.val v)) =
      freq (fun v => (x'.2.val v,y'.2.val v)) := by
    funext z
    exact congrArg (fun d => d.2.2.cell z.1 z.2) h
  obtain ⟨g,hg⟩ := same _ _ hf
  exact ⟨g,signed_ext (congrArg (fun d => d.2.1) h)
      (funext fun v => congrArg Prod.fst (congrFun hg v)),
    signed_ext (congrArg (fun d : Catalog a p q => d.1) h) (funext fun v => congrArg Prod.snd (congrFun hg v))⟩

theorem joint_onto (ha : ∑ i, a i = Fintype.card V) (d : Catalog a p q) :
    ∃ (x : Signed V a p) (y : Signed V a q), joint x y = d := by
  obtain ⟨τ,σ,M⟩ := d
  have hm : ∑ z : Fin n × Fin n, M.cell z.1 z.2 = Fintype.card V := by
    rw [Fintype.sum_prod_type]
    exact M.rows.total.trans ha
  obtain ⟨w,hw⟩ := realize _ hm
  let u := fun v => (w v).1
  let z := fun v => (w v).2
  have hu : Fits a σ.val (freq u) := by
    intro i
    rw [← paired u z i]
    change (∑ j, freq w (i,j)) + _ = _
    rw [hw]
    exact M.row i
  have hz : Fits a τ.val (freq z) := by
    intro j
    rw [← paired' u z j]
    change (∑ i, freq w (i,j)) + _ = _
    rw [hw]
    exact M.col j
  exact ⟨⟨σ,u,hu⟩,⟨τ,z,hz⟩,congrArg (Sigma.mk τ)
    (congrArg (Sigma.mk σ) (Table.ext (fun i j => congrFun hw (i,j))))⟩

end Alternant

end Cumulants

end
end CommutingLifts
