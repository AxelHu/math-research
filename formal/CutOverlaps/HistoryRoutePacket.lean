import CutOverlaps.HistoryRouteStage

/-! Criteria in terms of actual-letter conditional entropy. Public
entropy is charged once per packet. No reconstruction of the hidden
part of a segment from its coarse label is assumed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Route
open Cells Dictionary Line Angles
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} (q : Source K) {l : ℕ} (i : Fin l)

variable {V J : Type} (P : Word q.A l → V) (L : q.A → J)

theorem at_blank (Y : Cells q.A) :
    entropy (row q l) univ (atSite q i Y) (blank _) = entropy q.ν univ Y (blank _) :=
  current_entropy q i Y (blank _)

theorem single (D : Cells q.A) {b : ℝ}
    (h : stage q i P (label L) D b) :
    Clock.loss q id P i ≤ Dictionary.price q.ν id - Dictionary.price q.ν L +
      (entropy q.ν univ D (blank _) + b) := by
  letI := row_prob q l
  let W := atSite q i (label (id : q.A → q.A))
  let H := atSite q i (label L)
  let F := reading q i P
  have first : W.refines H := by
    intro w v hv
    exact congrArg L (show v i = w i from hv)
  have weak := gain (row q l) MeasurableSet.univ H (blank _) F W
    (fun x => by rw [blank_at]; exact subset_univ _) first
  have eq := balance (row q l) univ W (blank _) F
  rw [pair_unit,pair_unit] at eq
  rw [pair_unit] at weak
  have cost := tagged (row q l) H F (atSite q i D)
  rw [Cells.pair_comm F] at cost
  change entropy (row q l) univ W F ≤ _
  unfold Dictionary.price
  unfold stage at h
  linarith only [weak,eq,cost,h,at_blank q i (label L),
    at_blank q i (label (id : q.A → q.A)),at_blank q i D]

theorem three {R₁ R₂ R₃ D₁ D₂ D₃ : Cells q.A} {b₁ b₂ b₃ : ℝ}
    (coarse : Dictionary.price q.ν L ≤ entropy q.ν univ D₃ (blank _) +
      entropy q.ν univ R₁ D₁ + entropy q.ν univ R₂ D₂ + entropy q.ν univ R₃ D₃)
    (middle : D₁.refines D₂) (later : D₂.refines D₃)
    (second : D₁.refines R₂) (third : D₂.refines R₃)
    (h₁ : stage q i P R₁ D₁ b₁) (h₂ : stage q i P R₂ D₂ b₂)
    (h₃ : stage q i P R₃ D₃ b₃) :
    Clock.loss q id P i ≤ Dictionary.price q.ν id - Dictionary.price q.ν L +
      (entropy q.ν univ D₃ (blank _) + b₁ + b₂ + b₃) := by
  letI := row_prob q l
  let W := atSite q i (label (id : q.A → q.A))
  have full (D : Cells q.A) : W.refines (atSite q i D) := by
    intro w v hv
    change v i ∈ D.atPoint (w i)
    rw [show v i = w i from hv]
    exact D.mem _
  have mp := (current q i).measurable
  have p := triple (row q l) (reading q i P)
    (full D₁) (read_refines mp middle) (read_refines mp later)
    (full R₁) (read_refines mp second) (read_refines mp third)
  change entropy (row q l) univ W (reading q i P) ≤ _
  unfold stage at h₁ h₂ h₃
  unfold Dictionary.price
  unfold Dictionary.price at coarse
  linarith only [p,h₁,h₂,h₃,coarse,current_entropy q i R₁ D₁,current_entropy q i R₂ D₂,
    current_entropy q i R₃ D₃,at_blank q i (label (id : q.A → q.A))]

theorem combine {b B : ℝ} (ok : (l:ℝ) * b ≤ B)
    (h : ∀ i, Clock.loss q id P i ≤
      Dictionary.price q.ν id - Dictionary.price q.ν L + b) :
    Clock.FromRight q L P B := by
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add]
  exact add_le_add le_rfl ok

end CutOverlaps.History.Route
