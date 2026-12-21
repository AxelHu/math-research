import CutOverlaps.SlicePotential

/-! The complement and the event use different predictors.
Combining their prices leaves an integral of the ordinary
finite block information score on the event alone. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Chunk
open Cells

variable {A : Type*} [MeasurableSpace A] (p : Process A) {B : Set (Path A)}

def reward (W R : Cells (Path A)) (x : Path A) :=
  score p.law univ W (trivialCells A) x - score p.law univ W R x

theorem reward_integrable (W R : Cells (Path A)) : Integrable (reward p W R) p.law :=
  (score_integrable p.law univ W (trivialCells A)).sub (score_integrable _ _ _ _)

theorem reward_mean (W R : Cells (Path A)) :
    (∫ x, reward p W R x ∂p.law) = entropyOf p W - entropy p.law univ W R := by
  unfold reward entropyOf entropy
  rw [integral_sub (score_integrable _ _ _ _) (score_integrable _ _ _ _),
    setIntegral_univ,setIntegral_univ]

theorem reward_shift (W R : Cells (Path A)) (n : ℕ) (x : Path A) :
    reward p W R (shift n x) = reward p (Grid.moved W n) (Grid.moved R n) x := by
  have eq : Grid.moved (trivialCells A) n = trivialCells A := Cells.ext fun _ => rfl
  unfold reward
  rw [←pull_score (shift_preserving p n) W R,
    ←pull_score (shift_preserving p n) W (trivialCells A)]
  change score p.law univ (Grid.moved W n) (Grid.moved (trivialCells A) n) x - _ = _
  rw [eq]
  rfl

variable [MeasurableSingletonClass A] [Fintype A]

theorem localized_step (mB : MeasurableSet B) (Z F : Cells (Path A)) (n m : ℕ)
    (cheap : entropy p.law univ (Grid.moved F n) ((words A n).pair Z) ≤ 2) :
    potential p B Z n + (∫ x in B, reward p (words A m) F (shift n x) ∂p.law) -
      (exteriorInfo p m+2) ≤ potential p B Z (n+m) := by
  let U := Grid.moved (words A m) n
  let R := Grid.moved F n
  have e : (∫ x in B, reward p (words A m) F (shift n x) ∂p.law) =
      (∫ x in B, score p.law univ U (trivialCells A) x ∂p.law) -
        (∫ x in B, score p.law univ U R x ∂p.law) := by
    simp only [reward_shift p _ _ n]
    exact integral_sub (score_integrable _ _ _ _).integrableOn
      (score_integrable _ _ _ _).integrableOn
  have full : (∫ x in B, score p.law univ U (trivialCells A) x ∂p.law) +
      (∫ x in Bᶜ, score p.law univ U (trivialCells A) x ∂p.law) =
      entropyOf p (words A m) := by
    rw [integral_add_compl mB (score_integrable _ _ _ _),←entropy_shift p (words A m) n,
      entropyOf,entropy,setIntegral_univ]
    rfl
  have outside := predict p.law mB.compl MeasurableSet.univ (subset_univ _) U
    (show (words A n).refines (trivialCells A) from fun _ => subset_univ _)
  have inside := slice_predict p.law mB U ((words A n).pair Z) R
  rw [e,potential,potential,join_words,entropyOf,entropyOf,
    slice_chain _ MeasurableSet.univ,slice_chain _ mB.compl,slice_chain _ mB,
    pair_trivial,Cells.pair_comm Z]
  dsimp only [U,R] at inside outside full ⊢
  linarith only [inside,outside,full,cheap,before p n m]

end CutOverlaps.Chunk
