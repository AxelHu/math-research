module

public import PriceAccess.Doubled
public import OrderedTranslation.Consequences
public import OrderedGluing.Full
public import OrderedPhases.Perfect

/-! From ordered lifting to the exact optimum for joint contractions. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Access

open OrderedPhases OrderedPhases.Power

variable {p : ℕ} [Fact p.Prime]
  {X J : Type} [AddCommGroup X] [Module (ZMod p) X]
  [Fintype X] [Fintype J] (A : J → X →ₗ[ZMod p] ZMod p)

variable {I : Type} [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle)

/-- An arbitrary vector alphabet at a party, one scalar for each input. -/
def columns (A : J → X →ₗ[ZMod p] ZMod p) :
    (I → X) →ₗ[ZMod p] (J → I → ZMod p) where
  toFun x j i := A j (x i)
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

omit [Fintype X] [Fintype J] [Fintype I] [DecidableEq I] in
theorem columns_injective (hs : Separates (readout A)) :
    Function.Injective (columns (I := I) A) :=
  fun x y h => funext fun i => hs (x i) (y i) fun j =>
    congrFun (congrFun h j) i

def outcomes : Set ℝ :=
  {r | ∃ B C : J → (I → ZMod p) → (I → ZMod p) → ℂ, Contracts B ∧ Contracts C ∧
    r = ‖overlap (columns A) (jointLaw μ) (jointPhase q)
      (fun j u y => B j u y * C j u y)‖}

theorem joint_greatest (hs : Separates (readout A)) :
    IsGreatest (outcomes A μ q) (joint (readout A) μ q) :=
  doubled (columns A) (jointLaw μ) (jointPhase q) (columns_injective A hs)

variable [Nonempty J] {τ : ℝ}

theorem joint_bounds (hs : Separates (readout A)) (ht : 0 < τ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle),
        (∀ i x, τ ≤ (μ i).mass x) →
        ∃ b, IsGreatest (outcomes A μ q) b ∧ 0 < b ∧
          θ * (∑ i, loss (value (readout A) (μ i) (q i))) ≤ loss b ∧
          loss b ≤ ∑ i, loss (value (readout A) (μ i) (q i)) := by
  classical
  obtain ⟨θ,hθ,hu,he⟩ := uniform_of_lifts (readout A) hs (linear_lifts A) ht
  refine ⟨θ,hθ,hu,?_⟩
  intro I _ _ μ q hm
  have hv (i) : 0 < value (readout A) (μ i) (q i) :=
    ht.trans_le ((hm i 0).trans (atom_le _ _ _ hs 0))
  have hp := Finset.prod_pos (s := Finset.univ) (fun i _ => hv i)
  obtain ⟨h₁,h₂⟩ := he I μ q hm
  have hb := hp.trans_le h₁
  refine ⟨_,joint_greatest A μ q hs,hb,?_⟩
  rw [← loss_prod hv]
  have hl := Real.log_le_log hb h₂
  rw [Real.log_rpow hp] at hl
  unfold loss
  rw [mul_neg]
  exact ⟨neg_le_neg hl,neg_le_neg (Real.log_le_log hp h₁)⟩

def flat (X : Type) [Fintype X] [Nonempty X] : Law X where
  mass _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    positivity

def gap (f : X → Circle) : ℝ := loss (value (readout A) (flat X) f)

omit [Nonempty J] in
theorem gap_nonneg (f : X → Circle) (hs : Separates (readout A)) :
    0 ≤ gap A f := by
  have hx : 0 < (flat X).mass 0 := by simp [flat,Fintype.card_pos]
  exact loss_nonneg (hx.trans_le (atom_le _ _ _ hs _)) (value_le ..)

theorem gap_zero (f : X → Circle) (hs : Separates (readout A)) :
    gap A f = 0 ↔ Factors (readout A) f := by
  have hp (x : X) : 0 < (flat X).mass x := by simp [flat,Fintype.card_pos]
  have hv := (hp 0).trans_le (atom_le _ _ f hs 0)
  rw [gap,loss,neg_eq_zero,← Real.log_one,
    Real.log_injOn_pos.eq_iff hv (by simp),perfect_iff _ _ _ hp]

end PhasePrices.Access
