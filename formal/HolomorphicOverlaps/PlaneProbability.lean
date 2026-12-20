import HolomorphicOverlaps.PlaneFee

/-!
# The conditional return bound for a finite sequence of genuine transitions

The only geometric obstruction assumed at a marked time concerns
approximately intertwining graphs on the represented labels. There
is no assumption of matched mass, small relative entropy or a uniform
bound on the number of states.
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {ι κ I : Type*} {U : Type} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}
  {δ e a η B M α d : ℝ} {m : ℕ} {c : Coding ι U m}

structure Constants (D L : Set ℂ) (φ : ι → ℂ → ℂ) (c : Coding ι U m)
    (W : κ → List (Packet ι)) (e α η B M d : ℝ) : Prop where
  control : Control D L φ c W e η B M
  threshold : Threshold W α d
  nonempty : ∀ s, W s ≠ []

lemma Constants.positive (g : Constants D L φ c W e α η B M d) :
    0 < (α * d) ^ 2 / 16 := by
  have ha := g.threshold.floor
  have hd := g.threshold.positive
  positivity

theorem DiskAction.constants [Finite κ] [Finite U] (h : DiskAction Ω φ D L δ m A b e a W)
    (g : GuardDomain Ω D L φ) (c : Coding ι U m)
    {p : ℂ} {r : ℝ} (ha : A.Room p r e) (hn : ∀ s, b s ≠ s)
    (he : 0 < e) (hα : 0 < α) :
    ∃ η B M d, Constants D L φ c W e α η B M d := by
  obtain ⟨η, B, M, h₁⟩ := control g c W he
  obtain ⟨d, h₂⟩ := threshold W hα
  exact ⟨η, B, M, d, h₁, h₂, h.nonempty he.le ha hn⟩

variable [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

inductive Slice (w₀ : I → ℝ) (E : I → Prop) (C N : Cut I) (active : Prop)
    (D L : Set ℂ) (φ : ι → ℂ → ℂ) (c : Coding ι U m)
    (A : Layout κ) (b : κ → κ) (W : κ → List (Packet ι))
    (e α η M : ℝ) (u : Bool → κ) : Prop where
  | unmarked (h : ¬ active) {V : Type} [Fintype V] [DecidableEq V]
      (T : Transition w₀ E C N V)
  | marked (T : Transition w₀ E C N U) (hmin : ∀ i, α ≤ T.q i)
      (S R P Q : I → ℂ → ℂ) (ε : ℝ) (r : ℕ)
      (hr : CloseOn D R η) (hs : Representatives T D L (c.map φ) S R P Q ε)
      (hR : 2 ^ r * Fintype.card I < 3 ^ r)
      (hno : NoCore E N A b W R e (M * ε) u r)

variable {w₀ : I → ℝ} {E : I → Prop} {u : Bool → κ}

theorem Constants.return_bound [Nonempty I] (g : Constants D L φ c W e α η B M d)
    (h : GuardDomain Ω D L φ) (hw : DiskAction Ω φ D L δ m A b e a W)
    {k : ℕ} {J : Finset ℕ} (C : ℕ → Cut I)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1)
    (hstart : ∃ p, ∀ i, (C 0).past i = p) (hend : ∃ p, ∀ i, E i → (C k).label i = p)
    (hJ : J ⊆ Finset.range k)
    (hl : ∀ j < k, Slice w₀ E (C j) (C (j+1)) (j ∈ J)
      D L φ c A b W e α η M u) :
    probability w₀ E ≤ Real.exp (-(J.card * ((α * d) ^ 2 / 16)) / 2) := by
  apply guard_return C hw₀ ht hstart hend hJ
  intro j hj
  cases hl j hj with
  | unmarked h' T => exact .mk T fun hactive => (h' hactive).elim
  | marked T hmin S R P Q ε r hr hs hR hno =>
    exact .mk T fun _ => g.control.obstructed h hw g.nonempty g.threshold hr hs
      hmin hR u hno

end HolomorphicOverlaps.Packet
