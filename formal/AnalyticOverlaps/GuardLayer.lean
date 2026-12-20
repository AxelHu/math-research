import AnalyticOverlaps.GuardObstruction
import AnalyticOverlaps.GuardEvent

/-! A revealed prefix and its state can be encoded by representatives
in the finite sample space. At a prescribed step the alphabet may be
a singleton. A geometric obstruction is required only at marked steps. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset Real AnalyticOverlaps.Test

structure Cut (Ω : Type*) where
  past : Ω → Ω
  classify : Ω → Ω

variable {Ω U : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype U] [DecidableEq U]

def Cut.label (X : Cut Ω) := X.classify ∘ X.past

structure Transition (w₀ : Ω → ℝ) (E : Ω → Prop) (X Y : Cut Ω)
    (U : Type*) [DecidableEq U] where
  symbol : Ω → U
  q : U → ℝ
  pos : ∀ u, 0 < q u
  independent : ∀ u x, joint w₀ symbol X.past u x = q u * aggregate X.past w₀ x
  reveal : ∃ f : Ω → U × Ω, ∀ i, f (Y.past i) = (symbol i, X.past i)
  pred : U → Ω → Ω
  back : ∀ i, E i → pred (symbol i) (Y.label i) = X.label i

variable {w₀ : Ω → ℝ} {E : Ω → Prop} {X Y : Cut Ω}

def potential (w w₀ : Ω → ℝ) (X : Cut Ω) :=
  entropy (aggregate X.label w) + 2 * history w w₀ X.past

namespace Transition

variable (T : Transition w₀ E X Y U)

def Supported (f : U → PartialEquiv Ω Ω) : Prop :=
  ∀ u y, y ∈ (f u).source →
    ∃ i, E i ∧ T.symbol i = u ∧ Y.label i = y ∧ X.label i = f u y

/-- The obstruction involves only witnessed arrows and finite graphs.
Its statement is independent of the law conditioned on success. -/
def Obstructed (δ : ℝ) : Prop :=
  ∃ (R : ℕ) (cs : Bool → List (U × U)) (a d : ℝ),
    2^R * Fintype.card Ω < 3^R ∧ 0 < a ∧ 0 < d ∧ a*d ≤ 4 ∧
    (∀ u, a ≤ T.q u) ∧ (∀ s, 2*(cs s).length*d ≤ 1/10) ∧
    δ ≤ (a*d)^2 / 16 ∧
    ∀ f : U → PartialEquiv Ω Ω, T.Supported f → ¬ short (fun s => travel f (cs s)) R

theorem step_le (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1)
    (hp : 0 < probability w₀ E) :
    stepCost T.pred (joint (condition w₀ E) T.symbol Y.label) T.q ≤
      potential (condition w₀ E) w₀ Y - potential (condition w₀ E) w₀ X := by
  have hf := fee_bounded (condition_nonneg hw₀ hp) hw₀ (condition_support w₀ E)
    ((condition_total hp).trans ht.symm) T.symbol X.past Y.past X.classify
    T.pos T.independent T.reveal
  have he := joint_previous (condition w₀ E) T.symbol X.label Y.label T.pred
    (fun i hi => T.back i (condition_mem hi))
  unfold stepCost potential
  rw [he, joint_marginal, joint_marginal]
  change fee (joint (condition w₀ E) T.symbol X.label) T.q + _ ≤ _ at hf
  linarith

omit [Fintype U] in
theorem selected_supported [Nonempty Ω] (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hp : 0 < probability w₀ E) :
    T.Supported (selected T.pred (joint (condition w₀ E) T.symbol Y.label)
      (joint_nonneg (condition_nonneg hw₀ hp) T.symbol Y.label)) := by
  intro u y hy
  have h : 0 < joint (condition w₀ E) T.symbol Y.label u y :=
    branch_positive _ _ _ hy
  obtain ⟨i,hi,hu,hy'⟩ := joint_witness T.symbol Y.label h
  have hi' := condition_mem hi
  refine ⟨i,hi',hu,hy',?_⟩
  change X.label i = T.pred u y
  rw [← hu, ← hy']
  exact (T.back i hi').symm

theorem increment [Nonempty Ω] {δ : ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (ht : ∑ i, w₀ i = 1) (hp : 0 < probability w₀ E) (h : T.Obstructed δ) :
    δ ≤ potential (condition w₀ E) w₀ Y - potential (condition w₀ E) w₀ X := by
  obtain ⟨R,cs,a,d,hR,ha,hd,had,hmin,hcs,hδ,hno⟩ := h
  have hw := joint_nonneg (condition_nonneg hw₀ hp) T.symbol Y.label
  have h1 : ∑ y, marginal (joint (condition w₀ E) T.symbol Y.label) y = 1 := by
    rw [joint_marginal, aggregate_total, condition_total hp]
  refine hδ.trans (le_trans ?_ (T.step_le hw₀ ht hp))
  exact (stepCost_of_no_core T.pred hw T.pos h1 hR cs ha hd had hmin hcs
    (hno _ (T.selected_supported hw₀ hp))).le

end Transition
end AnalyticOverlaps.Guard
