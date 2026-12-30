module

public import PriceProfile.Event

/-!
# Consecutive gaps in a lifted angular coordinate

The last upper endpoint is the first input angle plus a period.
All other upper endpoints are the next coordinates of the input.
All cut coordinates are integrated on the same ambient turn of the
circle. The interval convention is open on the left and closed on
the right, so no boundary has to be counted twice.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Finset Function

variable {n : ℕ} {x : Point (Fin (n+1))} {τ : ℝ}

/-- Right endpoints for one ordered turn, wrapping at the last index. -/
def right (τ : ℝ) (x : Point (Fin (n+1))) : Point (Fin (n+1)) :=
  upper (fun i => i+1) τ {Fin.last n} x

theorem right_last (τ : ℝ) (x : Point (Fin (n+1))) :
    right τ x (Fin.last n) = x 0 + τ := by
  simp [right,upper,shift,Fin.last_add_one]

theorem right_next (τ : ℝ) (x : Point (Fin (n+1))) {i : Fin (n+1)} (hi : i < Fin.last n) :
    right τ x i = x (i+1) := by
  simp [right,upper,shift,hi.ne]

theorem right_le_of_lt (hx : Monotone x) (τ : ℝ) {i j : Fin (n+1)} (hij : i < j) :
    right τ x i ≤ x j := by
  have hi := hij.trans_le (Fin.le_last j)
  rw [right_next τ x hi]
  apply hx
  rw [Fin.le_iff_val_le_val,Fin.val_add_one_of_lt hi]
  exact Fin.lt_def.mp hij

theorem gaps_disjoint (hx : Monotone x) (τ : ℝ) : DisjointGaps x (right τ x) := by
  intro i j t hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact ((hi.2.trans (right_le_of_lt hx τ h)).not_gt hj.1).elim
  · exact h
  exact ((hj.2.trans (right_le_of_lt hx τ h)).not_gt hi.1).elim

theorem gaps_inside (hx : Monotone x) (hw : x (Fin.last n) ≤ x 0 + τ) (i : Fin (n+1)) :
    x 0 ≤ x i ∧ x i ≤ right τ x i ∧ right τ x i ≤ x 0 + τ := by
  refine ⟨hx (Fin.zero_le _),?_⟩
  rcases (Fin.le_last i).eq_or_lt with h | h
  · rw [h,right_last]
    exact ⟨hw,le_rfl⟩
  rw [right_next τ x h]
  refine ⟨hx ?_,(hx (Fin.le_last _)).trans hw⟩
  rw [Fin.le_iff_val_le_val,Fin.val_add_one_of_lt h]
  exact Nat.le_succ _

variable {F G : FieldOn (Fin (n+1))}

/-- The integral of the mixed derivative over consecutive gaps. -/
theorem Mixed.gaps (h : Mixed (List.finRange (n+1)) F G) (hm : Even (n+1))
    (hp : PeriodicIn τ F) (hz : Vanishes F) (x : Point (Fin (n+1)))
    (hr : F (fun i => x (i+1)) = F x) :
    rectangle x (right τ x) (List.finRange (n+1)) G x = 2 * F x := by
  have he : Even (Fintype.card (Fin (n+1))) := by simpa only [Fintype.card_fin] using hm
  exact h.invert (List.nodup_finRange _) (List.toFinset_finRange _)
    (fin_cycle _) he hp hz x hr {Fin.last n} x

/-- One ambient integral with the event indicator and normalized signed density. -/
def cutIntegral (τ : ℝ) (x : Point (Fin (n+1))) (G : FieldOn (Fin (n+1))) : ℝ :=
  rectangle (fun _ => x 0) (fun _ => x 0 + τ) (List.finRange (n+1))
    ((eachGap x (right τ x)).indicator (fun z => ((n+1).factorial : ℝ)⁻¹ * G z)) x

theorem Mixed.cutIntegral_eq (h : Mixed (List.finRange (n+1)) F G) (hm : Even (n+1))
    (hp : PeriodicIn τ F) (hz : Vanishes F)
    (hs : ∀ (π : Equiv.Perm (Fin (n+1))) y, F (y ∘ π) = F y)
    (hx : Monotone x) (hw : x (Fin.last n) ≤ x 0 + τ) :
    cutIntegral τ x G = 2 * F x := by
  have he : Even (Fintype.card (Fin (n+1))) := by simpa only [Fintype.card_fin] using hm
  let π : Equiv.Perm (Fin (n+1)) := Equiv.addRight 1
  have hr : F (fun i => x (i+1)) = F x := hs π x
  have hi := h.event (List.nodup_finRange _) (List.toFinset_finRange _)
    (gaps_disjoint hx τ) (gaps_inside hx hw) x
  rw [Fintype.card_fin] at hi
  exact hi.trans (h.separated_eq (List.nodup_finRange _) (List.toFinset_finRange _)
    (fin_cycle _) he hp hz x hr hs {Fin.last n} x)

end PhasePrices.Profile
