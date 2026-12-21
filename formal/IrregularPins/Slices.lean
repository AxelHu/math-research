import IrregularPins.Cells
import PairedEntropy.Swap

/-! Summation of zoom exceptions against the original masses of the coarse pin cells. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω : Type*} [Fintype Ω] {P : Law Ω} {R H A : ℝ} {G E : Ω → Prop}

theorem Tail.restrict {p : Ω → ℝ} (h : Tail P G R H A p) (he : ∀ x, E x → G x) :
    Tail P E R H A p := by
  obtain ⟨e,hm,hb⟩ := h
  exact ⟨e,(P.mass_mono (fun x hx => ⟨he x hx.1,hx.2⟩)).trans hm,hb⟩

variable {X Θ I B : Type*} [Fintype X] [Fintype Θ] (ρ : Law X) (κ : Law Θ)

def slice (V : Θ → B) (b : B) (T : Θ → Prop) (E : X × Θ → Prop) :=
  (κ.fibre V b).ev (fun θ => if T θ then ρ.mass (fun x => E (x,θ)) else 0)

theorem slice_identity (V : Θ → B) (b : B) (T : Θ → Prop) (E : X × Θ → Prop) :
    κ.mass (fun θ => V θ = b) * slice ρ κ V b T E =
      (ρ.pair κ).mass (fun x => V x.2 = b ∧ T x.2 ∧ E x) := by
  rw [← (ρ.pair κ).ev_indicator,pair_ev]
  unfold slice Law.ev
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro θ _
  rw [←mul_assoc,Law.fibre,Law.posterior_weight]
  by_cases hv : V θ = b
  · by_cases ht : T θ
    · simp [hv,ht,Law.mass,mark]
    · simp [ht,mark]
  · simp [hv,mark]

theorem total_slice [Fintype B] (V : Θ → B) (T : Θ → Prop) (E : X × Θ → Prop)
    {e : ℝ} (hs : ∀ b, 0 < κ.mass (fun θ => V θ = b) → slice ρ κ V b T E ≤ e) :
    (ρ.pair κ).mass (fun x => T x.2 ∧ E x) ≤ e := by
  rw [Law.mass_partition _ (pin V)]
  have ht : (∑ b, κ.mass (fun θ => V θ = b))*e = e :=
    (congrArg (fun r => r*e) (κ.read V).total).trans (one_mul e)
  apply le_trans _ ht.le
  rw [sum_mul]
  apply sum_le_sum
  intro b _
  unfold pin
  rw [←slice_identity ρ κ V b T E]
  rcases (κ.mass_nonneg (fun θ => V θ = b)).eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (hs b h) h.le

def ZoomTail (G : X × Θ → Prop) (T : Θ → Prop) (V : Θ → B) (Y : X × Θ → I)
    (R H A : ℝ) :=
  ∃ e : ℝ, R*(max 0 A*e) ≤ H ∧ ∀ b, 0 < κ.mass (fun θ => V θ = b) →
    slice ρ κ V b T (fun x => G x ∧ exp (-A) < subprob κ T V Y x) ≤ e

theorem zoom_sum [Fintype B] {G : X × Θ → Prop} {T : Θ → Prop} {V : Θ → B}
    {Y : X × Θ → I} (Z : ZoomTail ρ κ G T V Y R H A) :
    Tail (ρ.pair κ) (fun x => G x ∧ T x.2) R H A (subprob κ T V Y) := by
  obtain ⟨e,he,hz⟩ := Z
  refine ⟨e,?_,he⟩
  apply le_trans _ (total_slice ρ κ V T _ hz)
  exact (ρ.pair κ).mass_mono (fun _ h => ⟨h.1.2,h.1.1,h.2⟩)

end IrregularPins
