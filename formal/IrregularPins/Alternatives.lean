import IrregularPins.Gains

/-! The small and large information alternatives use one tilt and the same conditional histories. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {X Θ I J L : Type*} [Fintype X] [Fintype Θ] [Fintype I] [Fintype J] [Fintype L]
  {ρ : Law X} {κ : Law Θ} {Q : Law (X × Θ)} {G : X × Θ → Prop}
  {p s t w N D U q c β F A K H C E ζ : ℝ}

/-- The third alternative in the statement of a high class is the raw
subprobability tail with the full V_r cell as denominator. -/
def Alternative (ρ : Law X) (κ : Law Θ) (G : X × Θ → Prop)
    (Y : X × Θ → I) (Z : X × Θ → J) (V : Θ → L)
    (N D U q c β A R H C ζ : ℝ) : Prop :=
  (branching (pinPrior V) Y C ∧
    (∀ x, 0 < (ρ.pair κ).w x → G x → exp (-(q*D+ζ*N)) ≤ κ.massAt V x.2) ∧
    Tail (ρ.pair κ) G R H (q*D-A) (unscaled κ Y) ∧
    Tail (ρ.pair κ) G R H (q*U-A) (unscaled κ Z)) ∨
  ∃ (r : ℝ) (T : Θ → Prop) (W : Θ → L) (Y₀ : X × Θ → I),
    c*N ≤ D-r ∧ (∀ x, G x → T x.2) ∧ Refines Y₀ Y ∧ branching (pinPrior W) Y₀ C ∧
    Tail (ρ.pair κ) G R H (q*r-A) (unscaled κ Y₀) ∧
    Tail (ρ.pair κ) G R H ((q+β)*(D-r)) (subprob κ T W Y)

theorem alternative_bound {R : ℝ} (T : Transfer Q (ρ.pair κ) G K R)
    (S : Stops N D U q w c β F) (ha : 0 ≤ A) (hc : 0 ≤ C)
    {Y : X × Θ → I} {Z : X × Θ → J} {V : Θ → L}
    (W : Alternative ρ κ G Y Z V N D U q c β A R H C ζ)
    (B : PairBounds p s t w N E (h Q Y) (h Q Z) (v Q Y V)) :
    gain q w ζ β c * N ≤ allowance p s t q w N E F A K H C := by
  rcases W with ⟨hb,hp,hd,hu⟩|⟨r,T₀,W,Y₀,hr,ht,hy,hb,hd,hz⟩
  · exact low_bill S B (add_nonneg (add_nonneg ha T.nonneg) (hd.nonneg T.pos))
      (basic T hu) (low_depth T hc hb hp hd)
  · exact high_bill S B ha (add_nonneg T.nonneg (hd.nonneg T.pos)) hc hr
      (high_depth T hy hc hb ht hd hz)

/-- For a large initial energy the ordinary Tilt bounds give all transfer
information. The prior, support and the readings are those of this class. -/
theorem tilt_bound {J₀ : ℕ} {O : Type*} [Fintype O]
    (T : Tilt (X × Θ) O J₀) (hμ : T.μ = ρ.pair κ)
    (S : Stops N D U q w c β F) (ha : 0 ≤ A) (hc : 0 ≤ C)
    {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) (ht : ∀ x, T.A J₀ x ≤ b)
    {Y : X × Θ → I} {Z : X × Θ → J} {V : Θ → L}
    (W : Alternative ρ κ T.E Y Z V N D U q c β A (exp K) H C ζ)
    (B : ∀ hd : 0 < T.delta, log (b/T.delta) ≤ K →
      PairBounds p s t w N E (h (T.law hd) Y) (h (T.law hd) Z) (v (T.law hd) Y V))
    (hgap : allowance p s t q w N E F A K H C < gain q w ζ β c*N) :
    T.delta < b * exp (-K) := by
  by_contra! hd
  have hp := (mul_pos hb (exp_pos _)).trans_le hd
  have hr : b/T.delta ≤ exp K := by
    rw [exp_neg,← div_eq_mul_inv] at hd
    exact (div_le_iff₀ hp).mpr (by rw [mul_comm];exact (div_le_iff₀ (exp_pos K)).mp hd)
  have hk : log (b/T.delta) ≤ K := (log_le_log (div_pos hb hp) hr).trans_eq (log_exp K)
  have tr := of_tilt T hp hb ht he hk hr
  rw [hμ] at tr
  exact hgap.not_ge (alternative_bound tr S ha hc W (B hp hk))

end IrregularPins
