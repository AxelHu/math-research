module

public import OrderedGluing.Product

@[expose] public section

/-!
# Arbitrary joint tests after a gluing

Each visible question is an entire I-tuple. The test applied to that
tuple is neither assumed nor required to factor across coordinates.
-/

noncomputable section
open scoped ComplexConjugate

namespace OrderedPhases.Power.Link

variable {X J D I A : Type} (L : J → X → D) (S : J → Prop)

def phase (K : X → A) (q : X → Circle) (p : Link K) : Circle :=
  q (fst p) * (q (snd p))⁻¹

def copyTest (f : J → (I → D) → Ball) (r : Rest S) (z : I → D) : Ball :=
  let b := f r.1.val z
  if r.2 then b else ⟨conj b.val, by rw [Complex.norm_conj]; exact b.property⟩

variable [Fintype J] [DecidablePred S] (f : J → (I → D) → Ball)

def deleted (x : I → X) : ℂ :=
  ∏ j : Subtype S, (f j.val (jointReadouts L j.val x)).val

def kept (x : I → X) : ℂ :=
  ∏ j : {i : J // ¬ S i}, (f j.val (jointReadouts L j.val x)).val

theorem deleted_bound (x : I → X) : ‖deleted L S f x‖ ≤ 1 := by
  rw [deleted, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (f j.val _).property)

theorem deleted_stable (x y : I → X)
    (h : allKeys (bundle L S) x = allKeys (bundle L S) y) :
    deleted L S f x = deleted L S f y := by
  apply Finset.prod_congr rfl
  intro j _
  have he : jointReadouts L j.val x = jointReadouts L j.val y :=
    funext fun i => congrFun (congrFun h i) j
  rw [he]

theorem copy_prod (p : I → Link (bundle L S)) :
    ∏ r, (copyTest S f r (jointReadouts (questions L S) r p)).val =
      kept L S f (fun i => fst (p i)) * conj (kept L S f (fun i => snd (p i))) := by
  rw [Fintype.prod_prod_type, kept, kept, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.prod_bool]
  rfl

variable [Fintype I] (q : I → X → Circle)

theorem phase_prod (K : X → A) (p : I → Link K) :
    (jointPhase (fun i => phase K (q i)) p : ℂ) =
      (jointPhase q (fun i => fst (p i)) : ℂ) *
      conj (jointPhase q (fun i => snd (p i)) : ℂ) := by
  rw [jointPhase, jointPhase, jointPhase]
  simp only [phase, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Circle.coe_mul, Circle.coe_inv_eq_conj]

def visible (x : I → X) : ℂ := (jointPhase q x : ℂ) * kept L S f x

variable [Fintype X] [DecidableEq I]

theorem split_payoff (μ : I → Law X) :
    payoff (jointReadouts L) (jointLaw μ) (jointPhase q) f =
      average (jointLaw μ) (fun x => deleted L S f x * visible L S f q x) := by
  unfold payoff average
  apply Finset.sum_congr rfl
  intro x _
  rw [← Fintype.prod_subtype_mul_prod_subtype S (fun j => (f j (jointReadouts L j x)).val)]
  unfold deleted visible kept
  ring

variable [DecidableEq D]

theorem copy_payoff (ν : I → Law (Link (bundle L S))) :
    payoff (jointReadouts (questions L S)) (jointLaw ν)
      (jointPhase (fun i => phase (bundle L S) (q i))) (copyTest S f) =
    average (jointLaw ν) (fun p => visible L S f q (fun i => fst (p i)) *
      conj (visible L S f q (fun i => snd (p i)))) := by
  unfold payoff average
  apply Finset.sum_congr rfl
  intro p _
  simp only [visible, phase_prod, copy_prod, map_mul]
  ring

end OrderedPhases.Power.Link
