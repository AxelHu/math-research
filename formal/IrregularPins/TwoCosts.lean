import IrregularPins.Marked

/-! Two information estimates. Only a single common class is used under the tilted law. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {X Θ I B J : Type*} [Fintype X] [Fintype Θ] [Fintype I] [Fintype B]
  {ρ : Law X} {κ : Law Θ} {Q : Law (X × Θ)} {E : X × Θ → Prop}
  {K R A L H C : ℝ} (D : Transfer Q (ρ.pair κ) E K R)

def h (Q : Law (X × Θ)) (Y : X × Θ → B) := givenH Q Prod.fst Y
def v (Q : Law (X × Θ)) (Y : X × Θ → B) (V : Θ → I) :=
  givenH Q (bundle Prod.fst Y) (pin V)

include D

theorem basic {Y : X × Θ → B} (hb : Tail (ρ.pair κ) E R H A (unscaled κ Y)) :
    A-K-H ≤ h Q Y :=
  D.read _ _ hb (fun x hx _ => (full_mass ρ κ Y x hx).le)

theorem pay_pin {V : Θ → I} {Y : X × Θ → B} (hc : 0 ≤ C)
    (hb : branching (pinPrior V) Y C)
    (hp : ∀ x, 0 < (ρ.pair κ).w x → E x → exp (-L) ≤ κ.massAt V x.2) :
    h Q Y + v Q Y V ≤ L+C := by
  unfold h v
  rw [swap_cost]
  have hw : givenH Q Prod.fst (pin V) ≤ L := by
    refine le_trans (givenH_code Q Prod.fst (pin V) (fun _ => κ.read V) (fun _ _ => L)
      (fun _ _ _ => rfl) (fun x hx => hp x (D.ac _ hx) (D.support _ hx))
      (fun _ _ _ => rfl)) (Q.ev_const L).le
  exact add_le_add hw (givenH_cap Q hc hb)

/-- Low information at D. No extra KL or normalization price for the pin code. -/
theorem low_depth {V : Θ → I} {Y : X × Θ → B} (hc : 0 ≤ C)
    (hb : branching (pinPrior V) Y C)
    (hp : ∀ x, 0 < (ρ.pair κ).w x → E x → exp (-L) ≤ κ.massAt V x.2)
    (ha : Tail (ρ.pair κ) E R H A (unscaled κ Y)) :
    v Q Y V ≤ L+C-A+K+H := by
  linarith only [pay_pin D hc hb hp,basic D ha]

/-- High information at D. The class is known under Q. Under the product
reference law it remains part of the decoded event. -/
theorem zoom_cost {T : Θ → Prop} {V : Θ → I} {Y : X × Θ → B}
    (ht : ∀ x, E x → T x.2)
    (hz : Tail (ρ.pair κ) E R H L (subprob κ T V Y)) :
    L-K-H ≤ givenH Q (pinPrior V) Y := by
  have hh := D.read (pinPrior V) (marked (classOf T) Y) hz
    (fun x hx he => (marked_mass ρ κ T V Y hx (ht x he)).le)
  rwa [mark_free Q _ Y (T:=classOf T) (fun x hx => ht x (D.support _ hx))] at hh

/-- The coarse direction and the zoomed information can be added.
At most C nats of the coarse direction have to be charged back. -/
theorem high_depth [Fintype J] {T : Θ → Prop} {V : Θ → I}
    {Y : X × Θ → B} {Z : X × Θ → J} (hYZ : Refines Y Z)
    (hc : 0 ≤ C) (hb : branching (pinPrior V) Y C)
    (ht : ∀ x, E x → T x.2)
    (ha : Tail (ρ.pair κ) E R H A (unscaled κ Y))
    (hz : Tail (ρ.pair κ) E R H L (subprob κ T V Z)) :
    A+L-2*(K+H)-C ≤ h Q Z := by
  have hi : h Q Y + givenH Q (pinPrior V) Z - givenH Q (pinPrior V) Y ≤ h Q Z :=
    coarse_exchange Q Prod.fst hYZ (pin V)
  linarith only [hi,basic D ha,zoom_cost D ht hz,givenH_cap Q hc hb]

end IrregularPins
