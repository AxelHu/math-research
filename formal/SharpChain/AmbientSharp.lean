import SharpChain.ChainLabels

/-! Under the ambient width bound N, replacing each internal capacity
W j with min (W j) N is exact. This holds for both budget problems. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {W : ℕ → ℕ} {d N c : ℕ} {B : ℕ → Prop} {D z : ℝ}

def capped (W : ℕ → ℕ) (N j : ℕ) := min (W j) N

def AmbientEstimate (W : ℕ → ℕ) (N d : ℕ) (B : ℕ → Prop) (D : ℝ) : Prop :=
  ∀ (α : Type) [Lattice α] [OrderBot α] [OrderTop α] (r : α → ℕ)
    (S : Finset α) (w : α → ℝ),
    StrictMono r → r ⊤ - r ⊥ = d → (∀ x, 0 ≤ w x) →
    (∀ j, 1 ≤ j → j < d → (positiveLevel S r w (r ⊥+j)).card ≤ W j) →
    AmbientWidth α N → B (internalSupport S w).card →
    ∃ K ⊆ S, LinearSet K ∧ (∑ x ∈ S \ K, w x)^2 ≤ D * crossMass S S w

def AmbientSharp (W : ℕ → ℕ) (N d : ℕ) (B : ℕ → Prop) (D : ℝ) : Prop :=
  0 < D ∧ IsLeast {z | AmbientEstimate W N d B z} D ∧
    ∃ c, B c ∧ ∃ U : Witness (capped W N) d c D, ChainLabels U.carrier N ∧
      ∃ T ⊆ U.S, LinearSet T ∧ (∑ x ∈ U.S \ T, U.w x) = D

theorem Estimate.ambient (h : Estimate (capped W N) d B D) :
    AmbientEstimate W N d B D := by
  intro α _ _ _ r S w hr he hw hl ha hb
  exact h α r S w hr he hw (fun j hj hj' =>
    le_min (hl j hj hj') (ha.positive hr S w _)) hb

theorem AmbientEstimate.on_witness (h : AmbientEstimate W N d B z)
    (U : Witness (capped W N) d c D) (hc : B c) (hU : ChainLabels U.carrier N) :
    ∃ T ⊆ U.S, LinearSet T ∧ (∑ x ∈ U.S \ T, U.w x)^2 ≤ z * D := by
  have hd : U.r ⊤ - U.r ⊥ = d := by rw [U.high,U.low,Nat.sub_zero]
  have hs := h U.carrier U.r U.S U.w U.strict hd U.nonneg
    (fun j hj hj' => (U.positive_width j hj hj').trans (min_le_left _ _))
    hU.width (by rwa [U.inside_card])
  rwa [U.cross] at hs

theorem AmbientSharp.of_witness (hp : 0 < D) (he : AmbientEstimate W N d B D)
    (U : Witness (capped W N) d c D) (hc : B c) (hU : ChainLabels U.carrier N) :
    AmbientSharp W N d B D := by
  refine ⟨hp,⟨he,?_⟩,c,hc,U,hU,?_⟩
  · intro z hz
    obtain ⟨T,_,ht,hu⟩ := AmbientEstimate.on_witness hz U hc hU
    have hl := (pow_le_pow_left₀ hp.le (U.outside T ht) 2).trans hu
    rw [pow_two] at hl
    exact le_of_mul_le_mul_right hl hp
  obtain ⟨T,hT,ht,hu⟩ := he.on_witness U hc hU
  refine ⟨T,hT,ht,le_antisymm (le_of_sq_le_sq ?_ hp.le) (U.outside T ht)⟩
  rwa [pow_two D]

theorem ambient_profile_exact (hd : 2 ≤ d) (hN : 9600 ≤ N)
    (hw : ∀ j, 1 ≤ j → j < d → 9600 ≤ W j) :
    AmbientSharp W N d (fun _ => True) (value (capped W N) d) := by
  have hc (j) (hj : 1 ≤ j) (hj' : j < d) : 9600 ≤ capped W N j :=
    le_min (hw _ hj hj') hN
  have hs := profile_exact hd hc
  obtain ⟨m,h⟩ := (tiling_value (capped W N) d hd).full
    (fun j hj hj' => (by decide : 1 ≤ 9600).trans (hc j hj hj'))
  obtain ⟨U,hu⟩ := h.realize_labels le_rfl (by omega : 21 ≤ N)
    (fun j hj hj' => (by decide : 21 ≤ 9600).trans (hc j hj hj'))
    (fun _ _ _ => min_le_right _ _)
  exact AmbientSharp.of_witness hs.1 (Estimate.ambient hs.2.1.1) U trivial hu

theorem ambient_joint_exact {k q n : ℕ} (H : Settings k q) (hd : 2 ≤ d) (hN : k ≤ N)
    (hw : ∀ j, 1 ≤ j → j < d → k ≤ W j) (hn : baseCost q d ≤ n) :
    ∃ D, IsGreatest (feasible (capped W N) k d n) D ∧
      AmbientSharp W N d (fun m => m ≤ n) D := by
  have hc (j) (hj : 1 ≤ j) (hj' : j < d) : k ≤ capped W N j :=
    le_min (hw _ hj hj') hN
  obtain ⟨D,hD,hs⟩ := joint_exact H hd hc hn
  obtain ⟨m,hm,h⟩ := hD.1
  have hk := H.large
  obtain ⟨U,hu⟩ := h.realize_labels (by omega) (by omega : 21 ≤ N)
    (fun j hj hj' => (by omega : 21 ≤ k).trans (hc j hj hj'))
    (fun _ _ _ => min_le_right _ _)
  exact ⟨D,hD,AmbientSharp.of_witness hs.1 (Estimate.ambient hs.2.1.1) U hm hu⟩

end SharpChain.Profile
