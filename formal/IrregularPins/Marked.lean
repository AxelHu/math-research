import IrregularPins.Transfer
import PairedEntropy.Pin

/-! The mass of a marked cell. The denominator is the original coarse pin mass. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω A B : Type*} [Fintype Ω]

def marked (T : Ω → Prop) (Y : Ω → B) := bundle Y (fun x => decide (T x))

theorem mark_free (Q : Law Ω) (f : Ω → A) (Y : Ω → B) {T : Ω → Prop}
    (ht : ∀ x, 0 < Q.w x → T x) : givenH Q f (marked T Y) = givenH Q f Y := by
  rw [givenH_info,givenH_info]
  apply Q.ev_congr
  intro x hx
  have h : (Q.fibre f (f x)).massAt (marked T Y) x = (Q.fibre f (f x)).massAt Y x := by
    unfold Law.massAt
    rw [← Law.ev_indicator,← Law.ev_indicator]
    apply Law.ev_congr
    intro y hy
    have ht' := ht y (Q.in_fibre f hx hy).2
    simp [marked,bundle,ht x hx,ht']
  rw [info,info,h]

variable {X Θ I : Type*} [Fintype X] [Fintype Θ] (ρ : Law X) (κ : Law Θ)

def pin (V : Θ → I) (x : X × Θ) := V x.2

def classOf (T : Θ → Prop) (x : X × Θ) := T x.2

def unscaled (Y : X × Θ → B) (x : X × Θ) := κ.massAt (fun θ => Y (x.1,θ)) x.2

def subprob (T : Θ → Prop) (V : Θ → I) (Y : X × Θ → B) (x : X × Θ) :=
  κ.mass (fun θ => V θ = V x.2 ∧ T θ ∧ Y (x.1,θ) = Y x) / κ.massAt V x.2

theorem full_mass (Y : X × Θ → B) (x : X × Θ) (hx : 0 < (ρ.pair κ).w x) :
    ((ρ.pair κ).fibre Prod.fst x.1).massAt Y x = unscaled κ Y x := by
  obtain ⟨a,t⟩ := x
  have hp : 0 < ρ.w a := lt_of_le_of_ne (ρ.nonneg a) (fun e => by simp [Law.pair,← e] at hx)
  have hm : (ρ.pair κ).mass (fun y => y.1 = a) = ρ.w a := by
    simpa [Law.mass_true] using ρ.pair_section κ a (fun _ => True)
  have hh := (ρ.pair κ).massAt_pos Prod.fst hx
  rw [Law.massAt,Law.fibre,Law.posterior_mass _ _ _ hh]
  change (ρ.pair κ).mass (fun y => y.1 = a ∧ Y y = Y (a,t)) /
    (ρ.pair κ).mass (fun y => y.1 = a) = _
  have he : (ρ.pair κ).mass (fun y => y.1 = a ∧ Y y = Y (a,t)) =
      ρ.w a * unscaled κ Y (a,t) := by
    apply Eq.trans _ (ρ.pair_section κ a (fun θ => Y (a,θ) = Y (a,t)))
    apply Law.mass_congr
    rintro ⟨b,u⟩
    simp only [and_congr_right_iff]
    intro h
    rw [h]
  rw [he,hm,mul_div_cancel_left₀ _ hp.ne']

theorem marked_mass (T : Θ → Prop) (V : Θ → I) (Y : X × Θ → B)
    {x : X × Θ} (hx : 0 < (ρ.pair κ).w x) (ht : T x.2) :
    ((ρ.pair κ).fibre (pinPrior V) (pinPrior V x)).massAt (marked (classOf T) Y) x =
      subprob κ T V Y x := by
  rw [pair_posterior ρ κ V _ hx]
  obtain ⟨a,t⟩ := x
  have hp : 0 < κ.w t := lt_of_le_of_ne (κ.nonneg t) (fun e => by simp [Law.pair,← e] at hx)
  change T t at ht
  rw [pinMass,Law.massAt,Law.fibre,Law.posterior_mass _ _ _ (κ.massAt_pos V hp)]
  unfold subprob
  congr 1
  apply Law.mass_congr
  intro u
  simp [marked,bundle,classOf,ht,and_comm,and_left_comm]

end IrregularPins
