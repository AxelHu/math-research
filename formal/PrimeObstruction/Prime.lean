import PrimeObstruction.Plane

/-! # The prime-degree obstruction from an alternating form -/

namespace PrimeObstruction

open Finset
variable {p : ℕ} [Fact p.Prime]

def transverseLine (w : Point p) : Values p :=
  fun x => -w.2*x.1 + w.1*x.2

/-- The hypotheses on the negative exterior derivative of degree p−1
coefficients. The Euler identity is only needed at one direction. -/
structure FormLaws (A : Point p → Bracket p) (k : ZMod p) : Prop where
  weight : ∀ u v, Weight p (p-2) (fun w => A w u v)
  skew : ∀ w, Skew (A w)
  graphs : ∀ w, TransverseGraphs (A w) w
  euler : ∀ W, A (0,1) (diagonal (transverseLine (0,1))) W =
    k * ∑ x : Point p, (transverseLine (0,1) x)^(p-1) * (W.1 x - W.2 x)

lemma endpoint_value (hp : 2 < p) :
    (∑ x : Point p, (transverseLine (0,1) x)^(p-1) *
      ((mon p 0 - mon p (p-1)) x)) = 1 := by
  have he := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
  have hev : Even (p-1) := by
    obtain ⟨n, hn⟩ := he
    exact ⟨n, by omega⟩
  rw [Fintype.sum_prod_type]
  simp [transverseLine, mon, hev.neg_pow, mul_sub,
    sum_sub_distrib, ← mul_sum, sum_top, ZMod.card]

theorem FormLaws.zero (hp : 2 < p) {A : Point p → Bracket p} {k : ZMod p}
    (h : FormLaws A k) : k = 0 := by
  have hp' : PlaneLaws (fun w => mixed (A w)) :=
    ⟨fun u v => h.weight (diagonal u) (opposite v),
     fun w u v => transverse_pair hp (A w) w (h.skew w) (h.graphs w) u v⟩
  let d := mon p 0 - mon p (p-1)
  have he := hp'.endpoint hp
  change A (0,1) (diagonal (first p)) (opposite d) = 0 at he
  have hl : diagonal (transverseLine (0,1) : Values p) = -diagonal (first p) := by
    ext <;> simp [diagonal, transverseLine, first]
  have hw := h.euler (opposite d)
  rw [hl, map_neg, LinearMap.neg_apply, he, neg_zero] at hw
  have hh : ∀ x : Point p, (opposite d).1 x - (opposite d).2 x = -(2*d x) := by
    intro x
    simp only [opposite, Pi.neg_apply]
    ring
  have hs : ∀ x : Point p, (transverseLine (0,1) x)^(p-1) * -(2*d x) =
      -(2 * ((transverseLine (0,1) x)^(p-1) * d x)) := by
    intro x
    ring
  simp only [hh, hs, sum_neg_distrib, ← mul_sum] at hw
  unfold d at hw
  rw [endpoint_value hp, mul_one] at hw
  exact (mul_eq_zero.mp hw.symm).resolve_right (neg_ne_zero.mpr (two_ne hp))

end PrimeObstruction
