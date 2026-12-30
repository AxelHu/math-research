module

public import PriceGrid.Rectangles
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Flat spectrum of weighted regular rectangles

A nonzero row has a prescribed number of nonzero columns, and vice
versa. If each nonzero entry is a unit phase factoring across its two
endpoints then M M* M equals the product of the two degrees times M.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid.Rectangular
open scoped Classical Matrix

variable {W R B D E : Type} {r : W → R} {c : W → B}
variable {d : W → D} {b : W → E} (h : Rectangular r c)

include h in
theorem swap : Rectangular c r where
  joint x y he hf := h.joint x y hf he
  paste x y z he hf := by
    obtain ⟨w,hr,hc⟩ := h.paste z y x hf.symm he.symm
    exact ⟨w,hc,hr⟩

include h in
theorem degree (q : Reads r c d b) (x : W) :
    Nat.card {y | adjacent r c (r x) y} = Nat.card D := by
  let f : D → {y | adjacent r c (r x) y} :=
    fun t => ⟨_, (q.free x t).exists.choose, (q.free x t).exists.choose_spec.1, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      have hi := (q.free x i).exists.choose_spec
      have hj := (q.free x j).exists.choose_spec
      have hw := h.joint _ _ (hi.1.trans hj.1.symm) (congrArg Subtype.val he)
      exact hi.2.symm.trans ((congrArg d hw).trans hj.2)
    · rintro ⟨_,w,hw,rfl⟩
      exact ⟨d w, Subtype.ext (congrArg c ((q.free x (d w)).unique
        (q.free x (d w)).exists.choose_spec ⟨hw,rfl⟩))⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hf)).symm

theorem adjacent_swap (a : R) (y : B) : adjacent r c a y ↔ adjacent c r y a := by
  simp only [adjacent, and_comm]

variable (M : Matrix R B ℂ) (hm : HasSupport r c M)
variable (f : R → ℂ) (g : B → ℂ) (hf : ∀ x, M (r x) (c x) = f (r x) * g (c x))
variable (hu : ∀ x, ‖M (r x) (c x)‖ = 1)

include h hm hf hu in
private theorem cubic_entry (a x : R) (y b : B) :
    M a y * star (M x y) * M x b =
      if adjacent r c a y then (if adjacent r c x b then M a b else 0) else 0 := by
  have hz {i j} (hn : ¬adjacent r c i j) : M i j = 0 := not_not.mp (mt (hm _ _).mp hn)
  split
  next hay =>
    split
    next hxb =>
      obtain ⟨u,rfl,rfl⟩ := hay
      obtain ⟨v,rfl,rfl⟩ := hxb
      by_cases he : state r c u = state r c v
      · obtain ⟨w,hw,hz⟩ := (h.compatible v u).mpr he.symm
        obtain ⟨p,hp,hq⟩ := (h.compatible u v).mpr he
        have ha : M (r u) (c u) * M (r v) (c v) = M (r u) (c v) * M (r v) (c u) := by
          have hs := hf w
          have ht := hf p
          rw [hw,hz] at hs
          rw [hp,hq] at ht
          rw [hf,hf,hs,ht]
          ring
        rw [mul_right_comm, ha, mul_assoc, ← hw, ← hz,
          Complex.star_def, Complex.mul_conj', hu]
        simp
      · rw [hz (mt (h.compatible u v).mp he), hz (mt (h.compatible v u).mp (Ne.symm he))]
        simp
    next hn => simp [hz hn]
  next hn => simp [hz hn]

private theorem sum_over {T : Type} [Fintype T] (p : T → Prop)
    (v : ℂ) : (∑ t, if p t then v else 0) = (Nat.card {t | p t} : ℂ) * v := by
  rw [← Finset.sum_filter,Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

variable [Fintype R] [Fintype B] {D' E' : Type} {d' : W → D'} {b' : W → E'}

include h hm hf hu in
theorem cubic (q : Reads r c d b) (q' : Reads c r d' b') :
    M * Mᴴ * M = ((Nat.card D : ℂ) * Nat.card D') • M := by
  ext a y
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    cubic_entry h M hm f g hf hu]
  by_cases he : adjacent r c a y
  · obtain ⟨x,rfl,rfl⟩ := he
    simp only [sum_over (adjacent r c (r x)), h.degree q x]
    rw [← Finset.mul_sum, sum_over, mul_assoc]
    have hh : (fun i => adjacent r c i (c x)) = adjacent c r (c x) :=
      funext fun i => propext (adjacent_swap i _)
    rw [hh, h.swap.degree q' x]
  · simp [not_not.mp (mt (hm a y).mp he)]

end PhasePrices.Grid.Rectangular
