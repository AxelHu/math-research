import SidonTransfer
open Filter Set Topology
noncomputable section
namespace SidonTransfer.Independent
open Classical in
def cardAt (X : Set ℤ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 (⌊x⌋₊:ℤ)).filter (fun a => a∈X)).card
def distinctSums (X : Set ℤ) : Prop :=
  ∀ a∈X, ∀ b∈X, ∀ c∈X, ∀ d∈X, a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

/-- Independent restatement: set-valued integer Sidon property, actual
cardinalities at real thresholds, and supremum over all later real scales. -/
theorem paper_1_1 (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ (A S : Set ℤ), A.Infinite → distinctSums A → S.Infinite →
      (∀ s ∈ S, 0 < s) → ∃ B : Set ℤ, B.Infinite ∧ B ⊆ S ∧ distinctSums B ∧
        ∀ᶠ x : ℝ in atTop,
          k*(cardAt S x:ℝ)*(sSup ((fun y : ℝ => (cardAt A y:ℝ)/y) '' Set.Ici x))/
          (Real.log x*(Real.log (Real.log x))^(1+ε)) ≤ (cardAt B (8*x):ℝ) := by
  obtain ⟨k,hk,H⟩ := Transfer.main_profile ε hε
  refine ⟨k,hk,fun A S _ hA hS hpos => ?_⟩
  have u : ∀ n : ℕ, ∃ s ∈ S, (n:ℤ)<s := by
    intro n; by_contra h; push Not at h
    exact hS ((Set.finite_Icc (1:ℤ) n).subset (fun s hs => ⟨hpos s hs,h s hs⟩))
  obtain ⟨B,hsub,hgood,hB,hineq⟩ := H A S ((Transfer.good_iff A).1 hA) hpos u
  refine ⟨B,?_,hsub,(Transfer.good_iff B).2 hgood,hineq⟩
  intro fin
  obtain ⟨m,hm⟩ := fin.bddAbove
  obtain ⟨b,mb,large⟩ := hB m.toNat
  have := hm mb
  omega

#print axioms paper_1_1
end SidonTransfer.Independent
