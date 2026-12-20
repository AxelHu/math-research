import SharpChain.AmbientSharp

/-! The two closed formulas with a bound on the width of the whole
ambient lattice. No rank-wise restrictions are hypotheses here. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
open SharpChain.Separation

variable {N d c n : ℕ} {D s z : ℝ} {B : ℕ → Prop}

def WidthEstimate (N d : ℕ) (B : ℕ → Prop) (D : ℝ) : Prop :=
  ∀ (α : Type) [Lattice α] [OrderBot α] [OrderTop α] (r : α → ℕ)
    (S : Finset α) (w : α → ℝ),
    StrictMono r → r ⊤ - r ⊥ = d → (∀ x, 0 ≤ w x) →
    AmbientWidth α N → B (internalSupport S w).card →
    ∃ K ⊆ S, LinearSet K ∧ (∑ x ∈ S \ K, w x)^2 ≤ D * crossMass S S w

def WidthSharp (N d : ℕ) (B : ℕ → Prop) (D : ℝ) : Prop :=
  0 < D ∧ IsLeast {z | WidthEstimate N d B z} D ∧
    ∃ c, B c ∧ ∃ U : Witness (fun _ => N) d c D, ChainLabels U.carrier N ∧
      ∃ T ⊆ U.S, LinearSet T ∧ (∑ x ∈ U.S \ T, U.w x) = D

theorem Estimate.to_width (h : Estimate (fun _ => N) d B D) : WidthEstimate N d B D :=
  fun α _ _ _ r S w hr he hw ha hb =>
    h α r S w hr he hw (fun _ _ _ => ha.positive hr S w _) hb

theorem WidthEstimate.on_witness (h : WidthEstimate N d B z)
    (U : Witness (fun _ => N) d c D) (hc : B c) (hU : ChainLabels U.carrier N) :
    ∃ T ⊆ U.S, LinearSet T ∧ (∑ x ∈ U.S \ T, U.w x)^2 ≤ z * D := by
  have hd : U.r ⊤ - U.r ⊥ = d := by rw [U.high,U.low,Nat.sub_zero]
  have hs := h U.carrier U.r U.S U.w U.strict hd U.nonneg hU.width (by rwa [U.inside_card])
  rwa [U.cross] at hs

theorem WidthEstimate.lower (h : WidthEstimate N d B z) (hp : 0 < D)
    (U : Witness (fun _ => N) d c D) (hc : B c) (hU : ChainLabels U.carrier N) :
    D ≤ z := by
  obtain ⟨T,_,ht,hu⟩ := h.on_witness U hc hU
  have hs := (pow_le_pow_left₀ hp.le (U.outside T ht) 2).trans hu
  rw [pow_two] at hs
  exact le_of_mul_le_mul_right hs hp

theorem WidthSharp.of_comparison (he : WidthEstimate N d B D) (hp : 0 < s) (hle : D ≤ s)
    (U : Witness (fun _ => N) d c s) (hc : B c) (hU : ChainLabels U.carrier N) :
    WidthSharp N d B D := by
  have hd := le_antisymm hle (he.lower hp U hc hU)
  subst D
  refine ⟨hp,⟨he,fun _ hz => WidthEstimate.lower hz hp U hc hU⟩,c,hc,U,hU,?_⟩
  obtain ⟨T,hT,ht,hu⟩ := he.on_witness U hc hU
  refine ⟨T,hT,ht,le_antisymm (le_of_sq_le_sq ?_ hp.le) (U.outside T ht)⟩
  rwa [pow_two s]

theorem width_witness (hd : 2 ≤ d) (hN : 9600 ≤ N) :
    ∃ U : Witness (fun _ => N) d (baseCost N d)
      (Path.sharp d - (singleCount d:ℝ)/N), ChainLabels U.carrier N := by
  have h := base_allocation (W := fun _ => N) (k := N) (fun _ => le_rfl) 0 d hd
  rw [Nat.zero_add] at h
  exact h.realize_labels (by omega) (by omega) (fun _ _ _ => by omega) (fun _ _ _ => le_rfl)

theorem whole_width_exact (hd : 2 ≤ d) (hN : 9600 ≤ N) :
    WidthSharp N d (fun _ => True) (Path.sharp d - (singleCount d:ℝ)/N) := by
  obtain ⟨U,hU⟩ := width_witness hd hN
  have he := uniform_exact hd hN
  exact WidthSharp.of_comparison (Estimate.to_width he.2.1.1) he.1 le_rfl U trivial hU

theorem whole_width_total (hd : 2 ≤ d) (hN : 9600 ≤ N)
    (hq : 19221 ≤ average d n) :
    WidthSharp N d (fun m => m ≤ n)
      (Path.sharp d - max (budgetLoss d n) ((singleCount d:ℝ)/N)) := by
  have he : WidthEstimate N d (fun m => m ≤ n)
      (Path.sharp d - max (budgetLoss d n) ((singleCount d:ℝ)/N)) :=
    Estimate.to_width (uniform_total_exact hd hN hq).2.1.1
  obtain ⟨_,ht,hc⟩ := budget_parameters hq
  rcases le_or_gt N (average d n) with h|h
  · obtain ⟨U,hU⟩ := width_witness hd hN
    have := base_mono h d
    exact WidthSharp.of_comparison he (uniform_exact hd hN).1
      (sub_le_sub_left (le_max_right _ _) _) U (by omega) hU
  have ha := balanced_allocation (W := fun _ => N) (fun _ => h) hd ht.le
  rw [hc] at ha
  obtain ⟨U,hU⟩ := ha.realize_labels (by omega) (by omega : 21 ≤ N)
    (fun _ _ _ => by omega) (fun _ _ _ => le_rfl)
  exact WidthSharp.of_comparison he (balanced_pos hd hq)
    (sub_le_sub_left (le_max_left _ _) _) U le_rfl hU

end SharpChain.Profile
