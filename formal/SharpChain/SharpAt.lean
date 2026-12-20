import SharpChain.Realize

/-! Sharpness is a least universal constant, together with a finite
lattice attaining it. The universal bound permits infinite ambient lattices. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
open SharpChain.Separation

/-- A capacity profile W and a predicate B on the total number of
positive interior points. -/
def Estimate (W : ℕ → ℕ) (d : ℕ) (B : ℕ → Prop) (D : ℝ) : Prop :=
  ∀ (α : Type) [Lattice α] [OrderBot α] [OrderTop α] (r : α → ℕ)
    (S : Finset α) (w : α → ℝ),
    StrictMono r → r ⊤ - r ⊥ = d → (∀ x, 0 ≤ w x) →
    (∀ j, 1 ≤ j → j < d → (positiveLevel S r w (r ⊥+j)).card ≤ W j) →
    B (internalSupport S w).card →
    ∃ K ⊆ S, LinearSet K ∧ (∑ x ∈ S \ K, w x)^2 ≤ D * crossMass S S w

/-- The witness has P = D and every chain leaves mass at least D.
The final equality therefore supplies an actual closest chain. -/
def SharpAt (W : ℕ → ℕ) (d : ℕ) (B : ℕ → Prop) (D : ℝ) : Prop :=
  0 < D ∧ IsLeast {z | Estimate W d B z} D ∧
    ∃ c, B c ∧ ∃ U : Witness W d c D,
      ∃ T ⊆ U.S, LinearSet T ∧ (∑ x ∈ U.S \ T, U.w x) = D

variable {W : ℕ → ℕ} {d c n k q : ℕ} {B : ℕ → Prop} {D : ℝ}

theorem Estimate.on_witness {z : ℝ} (h : Estimate W d B z)
    (U : Witness W d c D) (hc : B c) :
    ∃ T ⊆ U.S, LinearSet T ∧ (∑ x ∈ U.S \ T, U.w x)^2 ≤ z * D := by
  have hd : U.r ⊤ - U.r ⊥ = d := by rw [U.high,U.low,Nat.sub_zero]
  have hs := h U.carrier U.r U.S U.w U.strict hd U.nonneg U.positive_width
    (by rwa [U.inside_card])
  rwa [U.cross] at hs

theorem SharpAt.of_witness (hp : 0 < D) (he : Estimate W d B D)
    (U : Witness W d c D) (hc : B c) : SharpAt W d B D := by
  refine ⟨hp,⟨he,?_⟩,c,hc,U,?_⟩
  · intro z hz
    obtain ⟨T,_,ht,hu⟩ := Estimate.on_witness hz U hc
    have hl := (pow_le_pow_left₀ hp.le (U.outside T ht) 2).trans hu
    rw [pow_two] at hl
    exact le_of_mul_le_mul_right hl hp
  obtain ⟨T,hT,ht,hu⟩ := he.on_witness U hc
  refine ⟨T,hT,ht,le_antisymm (le_of_sq_le_sq ?_ hp.le) (U.outside T ht)⟩
  rwa [pow_two D]

/-- Exact sharp coefficient for arbitrary unequal internal rank capacities. -/
theorem profile_exact (hd : 2 ≤ d) (hw : ∀ j, 1 ≤ j → j < d → 9600 ≤ W j) :
    SharpAt W d (fun _ => True) (value W d) := by
  have hp : 0 < value W d := by
    let V := fun j => max 9600 (W j)
    have hv : value W d = value V d :=
      value_congr fun j hj hj' => (max_eq_right (hw j hj hj')).symm
    rw [hv]
    exact value_pos (fun _ => le_max_left _ _) d hd
  obtain ⟨c,⟨U⟩⟩ := (tiling_value W d hd).realize
    (fun j hj hj' => le_trans (by decide : 21 ≤ 9600) (hw j hj hj'))
  refine SharpAt.of_witness hp ?_ U trivial
  intro α _ _ _ r S w hr h hw' hl _
  subst d
  obtain ⟨T,ht,hT,_,hb⟩ := rank_profile hr hd hw' hw hl
  exact ⟨T,ht,hT,hb⟩

theorem uniform_exact (hd : 2 ≤ d) (hn : 9600 ≤ n) :
    SharpAt (fun _ => n) d (fun _ => True)
      (Path.sharp d - (singleCount d:ℝ)/n) := by
  rw [← uniform_value (show 4 ≤ n by omega) hd]
  exact profile_exact hd (fun _ _ _ => hn)

/-- Both the finite allocation problem and the sharp universal constant
attain the same value, with an explicit lattice witness. -/
theorem joint_exact (H : Settings k q) (hd : 2 ≤ d)
    (hw : ∀ j, 1 ≤ j → j < d → k ≤ W j) (hn : baseCost q d ≤ n) :
    ∃ D, IsGreatest (feasible W k d n) D ∧ SharpAt W d (fun c => c ≤ n) D := by
  obtain ⟨z,hz,hp⟩ := allocation_maximum H hd hw hn
  obtain ⟨c,hc,ha⟩ := hz.1
  have hk := H.large
  obtain ⟨U⟩ := ha.realize (by omega) (fun j hj hj' =>
    (show 21 ≤ k by omega).trans (hw j hj hj'))
  refine ⟨z,hz,SharpAt.of_witness hp ?_ U hc⟩
  intro α _ _ _ r S w hr h hw' hl hs
  subst d
  obtain ⟨z',hz',_,T,ht,hT,_,hb⟩ := joint_budget H hr hd hw' hw hl hn hs
  rw [hz'.unique hz] at hb
  exact ⟨T,ht,hT,hb⟩

end SharpChain.Profile
