import IrregularPins.Slices
import IrregularPins.Alternatives

/-! The actual low/high class supplies the appropriate two-part reading. A class of zero mass is never normalized. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {X Θ I B : Type*} [Fintype X] [Fintype Θ] [Fintype I] [Fintype B]
  {ρ : Law X} {κ : Law Θ} {G : X × Θ → Prop}
  {Y : ℕ → X × Θ → I} {V : ℕ → Θ → B}
  {D U : ℕ} {N d q ζ β e R A H C : ℝ}

def chosen (κ : Law Θ) (V : ℕ → Θ → B) (q ζ N : ℝ) (D : ℕ)
    (j : Option (Fin (D+1))) (θ : Θ) := bucket κ V q ζ N D θ = j

def portion (G : X × Θ → Prop) (T : Θ → Prop) (x : X × Θ) := G x ∧ T x.2

/-- The zoom hypothesis is the per-cube exception bound at the geometric
interface. Its scale and descendant preconditions are both proved below. -/
structure Readings (ρ : Law X) (κ : Law Θ) (G : X × Θ → Prop)
    (Y : ℕ → X × Θ → I) (V : ℕ → Θ → B) (D U : ℕ) (N d q ζ β e R A H C : ℝ) : Prop where
  regular : Regular κ V ζ N D d e
  nested : ∀ i ≤ D, Refines (Y i) (Y D)
  directions : ∀ i ≤ D, branching (pinPrior (V i)) (Y i) C
  outgoing : ∀ i, i ≤ D ∨ i = U → Tail (ρ.pair κ) G R H (q*bits i-A) (unscaled κ (Y i))
  zoom : ∀ r : Fin (D+1), zoomFraction d ζ*N ≤ bits D-bits r →
    (∀ θ, chosen κ V q ζ N D (some r) θ → ∀ i, r.val ≤ i → i ≤ D →
      restrictedCell κ V q ζ N D (some r) r i θ ≤ exp (-((q+ζ)*(bits i-bits r)))) →
    ZoomTail ρ κ G (chosen κ V q ζ N D (some r)) (V r) (Y D) R H ((q+β)*(bits D-bits r))

theorem select_reading (W : Readings ρ κ G Y V D U N d q ζ β e R A H C)
    (hd : 0 < d) (hq : 0 ≤ q) (hz : 0 ≤ ζ)
    (j : Option (Fin (D+1))) (hp : ∃ θ, 0 < κ.w θ ∧ chosen κ V q ζ N D j θ) :
    Alternative ρ κ (portion G (chosen κ V q ζ N D j)) (Y D) (Y U) (V D)
      N (bits D) (bits U) q (zoomFraction d ζ) β A R H C ζ := by
  rcases j with _|r
  · refine Or.inl ⟨W.directions D le_rfl,?_,
      (W.outgoing D (Or.inl le_rfl)).restrict (fun _ h => h.1),
      (W.outgoing U (Or.inr rfl)).restrict (fun _ h => h.1)⟩
    intro x hx he
    have h₁ : 0 < κ.w x.2 := lt_of_le_of_ne (κ.nonneg x.2)
      (fun h => by simp [Law.pair,← h] at hx)
    exact light_code κ V q ζ N D h₁ he.2
  · obtain ⟨θ,hp,ht⟩ := hp
    have hr := enough_time κ V q ζ N D hd hq hz W.regular hp (r:=r) ht
    have hrd := Nat.le_of_lt_succ r.isLt
    refine Or.inr ⟨bits r,chosen κ V q ζ N D (some r),V r,Y r,hr,fun _ h => h.2,
      W.nested r hrd,W.directions r hrd,
      (W.outgoing r (Or.inl hrd)).restrict (fun _ h => h.1),?_⟩
    exact zoom_sum ρ κ (W.zoom r hr (fun _ h _ _ hi => descendant κ V q ζ N D hi h))

end IrregularPins
