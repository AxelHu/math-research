module

public import FourReverse.Model

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

variable {G Y X : Type*} [AddCommGroup G] [AddCommGroup Y]
  {L : I → Y →+ G} {s : Y → Angle}

open Equiv

namespace Model

variable (R : Model L s X)

/-- An operator supported at a single player commutes with the normalized
operations at other sites and with the scalar action. -/
def At (i : I) (a : Perm X) : Prop :=
  (∀ t, Commute a (R.scalar t)) ∧ ∀ j, i ≠ j → ∀ y, Commute a (R.V j y)

variable {R} {i : I} {a b : Perm X}

lemma At.mul (ha : R.At i a) (hb : R.At i b) : R.At i (a*b) :=
  ⟨fun t => (ha.1 t).mul_left (hb.1 t),
    fun j h y => (ha.2 j h y).mul_left (hb.2 j h y)⟩

lemma At.inv (ha : R.At i a) : R.At i a⁻¹ :=
  ⟨fun t => (ha.1 t).inv_left, fun j h y => (ha.2 j h y).inv_left⟩

variable (R)

lemma at_site (i : I) (x : G) : R.At i (R.V i x) :=
  ⟨fun t => (R.central t i x).symm, fun _ h y => R.sites h _ y⟩

lemma at_multiplier (i : I) (x y : G) : R.At i (R.multiplier i x y) :=
  ((R.at_site i x).mul (R.at_site i y)).mul (R.at_site i (x+y)).inv

lemma multiplier_apart {i j : I} (h : i ≠ j) (x y z w : G) :
    Commute (R.multiplier i x y) (R.multiplier j z w) := by
  have hc := (R.at_multiplier i x y).2 j h
  exact ((hc z).mul_right (hc w)).mul_right (hc _).inv_right

/-- An algebraic substitute for taking the cyclic subspace. -/
def core (z : X) : Prop :=
  ∀ (i : I) (a : Perm X), R.At i a → a R.state = R.state → a z = z

lemma core_state : R.core R.state := fun _ _ _ h => h

lemma core_scalar {x : X} (hx : R.core x) (t : Angle) : R.core (R.scalar t x) := by
  intro i a ha he
  rw [move (ha.1 _), hx i a ha he]

lemma fixed_factor {f : I → Perm X} (hf : Apart f f) (i : I) (a : Perm X)
    (ha : ∀ j, i ≠ j → Commute a (f j))
    (he : a (joint f R.state) = joint f R.state) :
    a (f i R.state) = f i R.state := by
  let g (j : I) := if j = i then (1 : Perm X) else f j
  let h (j : I) := if j = i then f i else 1
  have hg : Commute a (joint g) := by
    apply joint_commute
    intro j
    by_cases hj : j = i
    · simp [g,hj]
    simpa [g,hj] using ha j (Ne.symm hj)
  have hp : Apart g h := by
    intro j k hjk
    by_cases hk : k = i
    · subst k
      simpa [g,h,hjk] using hf _ _ hjk
    simp [h,hk]
  have hj : joint f = joint g * f i := by
    have e : g*h = f := by
      funext j
      by_cases hji : j = i <;> simp [g,h,hji]
    rw [← e, joint_mul hp, joint_single (f := h) i (by intro j hji; simp [h,hji])]
    simp [g,h]
  rw [hj, Perm.mul_apply, move hg] at he
  exact (joint g).injective he

lemma core_factor {f : I → Perm X} (hf : Apart f f)
    (ha : ∀ i, R.At i (f i))
    (hc : ∀ j a, R.At j a → ∀ k, j ≠ k → Commute a (f k)) (t : Angle)
    (he : joint f R.state = R.scalar t R.state)
    {x : X} (hx : R.core x) (i : I) : R.core (f i x) := by
  intro j a hj hfix
  by_cases hji : j = i
  · subst j
    have hs := R.fixed_factor hf i a (hc i a hj) (by
      rw [he, move (hj.1 _), hfix])
    have hu : (f i)⁻¹ * a * f i ∈ {g | R.At i g} :=
      ((ha i).inv.mul hj).mul (ha i)
    have hz : ((f i)⁻¹ * a * f i) R.state = R.state := by
      rw [Perm.mul_apply, Perm.mul_apply, hs, ← Perm.mul_apply, inv_mul_cancel]
      rfl
    have hr := congrArg (f i) (hx i _ hu hz)
    rw [← Perm.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
      Perm.mul_apply] at hr
    exact hr
  rw [move (hc j a hj i hji), hx j a hj hfix]

end Model

end FourReverse
