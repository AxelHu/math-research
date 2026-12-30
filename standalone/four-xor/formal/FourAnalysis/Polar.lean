module

public import FourAnalysis.Quadratic

@[expose] public section

/-!
# Cross-polarization and its radical

The mixed pairing takes an S-shift first and an R-shift second.
This convention makes the radical a subgroup of the S-coordinate.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W]
  {R S : X →+ W} {q : X → ℂ}

lemma unit_mul_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

lemma unit_diff {f : X → ℂ} (hf : ∀ z, ‖f z‖ = 1) (a z : X) :
    ‖diff a f z‖ = 1 := by
  rw [diff, norm_mul, Complex.norm_conj, hf, hf, one_mul]

lemma recover_diff {f : X → ℂ} (hf : ∀ z, ‖f z‖ = 1) (a z : X) :
    diff a f z * f z = f (z + a) := by
  rw [diff, mul_assoc, mul_comm (conj _), unit_mul_conj (hf z), mul_one]

lemma second_constant (hq : Quadratic q) (a b z : X) :
    diff b (diff a q) z = diff b (diff a q) 0 := by
  have he := recover_diff (unit_diff (unit_diff hq.1 a) b) z 0
  rw [hq.2, one_mul, zero_add] at he
  exact he.symm

lemma second_comm (f : X → ℂ) (a b z : X) :
    diff b (diff a f) z = diff a (diff b f) z := by
  simp only [diff, map_mul, Complex.conj_conj, add_right_comm z b a]
  ring

lemma second_add (hq : Quadratic q) (a b c : X) :
    diff (b + c) (diff a q) 0 = diff b (diff a q) 0 * diff c (diff a q) 0 := by
  rw [← second_constant hq a c b]
  let f := diff a q
  calc
    _ = f (b + c) * conj (f 0) := by rw [diff, zero_add]
    _ = f (b + c) * conj (f 0) * (f b * conj (f b)) := by
      rw [unit_mul_conj (unit_diff hq.1 a b), mul_one]
    _ = diff b f 0 * diff c f b := by
      rw [diff, diff, zero_add]
      ring

/-- The mixed polarization, with the S-input listed first. -/
def mixed (h : Coordinates R S) (q : X → ℂ) (k t : W) : ℂ :=
  diff (h.lift t) (diff (h.symm.lift k) q) 0

lemma mixed_formula (h : Coordinates R S) (q : X → ℂ) (k t : W) :
    mixed h q k t =
      q (h.pair.symm (t, k)) * q 0 *
        conj (q (h.pair.symm (t, 0)) * q (h.pair.symm (0, k))) := by
  have he : h.lift t + h.symm.lift k = h.pair.symm (t, k) := by
    apply h.pair.injective
    rw [h.pair.apply_symm_apply, h.coords, map_add, map_add, h.first_lift, h.second_lift,
      h.symm.first_lift, h.symm.second_lift, add_zero, zero_add]
  have hs : h.symm.lift k = h.pair.symm (0, k) := by
    apply h.pair.injective
    rw [h.pair.apply_symm_apply, h.coords, h.symm.first_lift, h.symm.second_lift]
  have hr : h.lift t = h.pair.symm (t, 0) := rfl
  simp only [mixed, diff, zero_add, he]
  simp only [hs, hr, map_mul, Complex.conj_conj]
  ring

lemma mixed_add_left (h : Coordinates R S) (hq : Quadratic q) (k l t : W) :
    mixed h q (k + l) t = mixed h q k t * mixed h q l t := by
  unfold mixed
  rw [map_add, second_comm, second_add hq, second_comm q _ (h.symm.lift k),
    second_comm q _ (h.symm.lift l)]

lemma mixed_add_right (h : Coordinates R S) (hq : Quadratic q) (k t u : W) :
    mixed h q k (t + u) = mixed h q k t * mixed h q k u := by
  unfold mixed
  rw [map_add, second_add hq]

/-- Vanishing of the cross-polarization character at a given shift. -/
def InRadical (h : Coordinates R S) (q : X → ℂ) (k : W) : Prop :=
  ∀ t, mixed h q k t = 1

def radical (h : Coordinates R S) (hq : Quadratic q) : AddSubgroup W where
  carrier := {k | InRadical h q k}
  zero_mem' := by
    intro t
    unfold mixed
    rw [map_zero, second_comm, diff, add_zero, unit_mul_conj (unit_diff hq.1 _ _)]
  add_mem' := by
    intro k l hk hl t
    rw [mixed_add_left h hq, hk t, hl t, one_mul]
  neg_mem' := by
    intro k hk t
    have e : mixed h q 0 t = 1 := by
      unfold mixed
      rw [map_zero, second_comm, diff, add_zero, unit_mul_conj (unit_diff hq.1 _ _)]
    simpa only [add_neg_cancel, e, hk t, one_mul] using (mixed_add_left h hq k (-k) t).symm

open scoped Classical in
def radicalSize [Fintype W] (h : Coordinates R S) (q : X → ℂ) : ℕ :=
  (univ.filter (InRadical h q)).card

lemma radicalSize_eq [Fintype W] (h : Coordinates R S) (hq : Quadratic q) :
    radicalSize h q = Nat.card (radical h hq) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (InRadical h q)).symm

end
end FourAnalysis
