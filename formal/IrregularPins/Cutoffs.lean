import IrregularPins.Row
import IrregularPins.Alternatives

/-! The two stopping positions in a row. Radial overshoot and the missing angular prefix are charged only once. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω F I A B : Type*} [Fintype Ω] [Fintype F] [Fintype I] [Fintype A] [Fintype B]
  {Q : Law Ω} {J : ℕ} {p l C : ℝ} {f : Ω → F} {X : ℕ → Ω → I}
  {Y : ℕ → Ω → A} {V : ℕ → Ω → B} {S T bad : ℕ → Ω → Prop}

omit [Fintype Ω] [Fintype F] [Fintype A] [Fintype B] in
theorem joint_base (f : Ω → F) (Y : ℕ → Ω → A) (V : ℕ → Ω → B) (i : ℕ) :
    Refines f (joint f Y V i) := (first_ref _ _).trans (first_ref _ _)

omit [Fintype F] [Fintype A] [Fintype B] in
theorem first_fee {u : ℕ} (Q : Law Ω) (f : Ω → F) (Y : ℕ → Ω → A) (V : ℕ → Ω → B)
    (hv : ∀ i < u, Refines (V (i+1)) (V i)) :
    (∑ i ∈ range u, fee Q f Y V i) = 0 := by
  apply sum_eq_zero
  intro i hi
  exact determined Q ((hv i (mem_range.mp hi)).trans ((second_ref _ _).trans (first_ref _ _)))

theorem Row.last_fee {u : ℕ} {G : Type*} [Fintype G] {K : ℝ}
    (D : Row Q J p l C f X Y V S T bad) (hu : u ≤ J)
    (anchor : Ω → A) (Y₀ : Ω → A) (V₀ : Ω → G)
    (hn : 0 ≤ K) (hd : branching (bundle f anchor) Y₀ K)
    (hpin : branching V₀ (V u) K)
    (hs : ∀ i < u, Refines (V (i+1)) (V i) ∨ Refines anchor (Y (i+1))) :
    (∑ i ∈ range u, fee Q f Y V i) ≤ givenH Q (bundle f Y₀) V₀ + 2*K := by
  apply le_trans (radial_sum Q f Y V anchor (fun i hi => D.pin i (hi.trans_le hu)) hs)
  linarith only [adjust_stop Q f anchor Y₀ V₀ (V u),givenH_cap Q hn hd,givenH_cap Q hn hpin]

/-- The actual D and U symbols may differ from the nearest stops in the
chosen residue class by a bounded number of digits. -/
structure Cutoffs (J : ℕ) (f : Ω → F) (Y : ℕ → Ω → A) (V : ℕ → Ω → B)
    (Yd Yu : Ω → A) (Vd : Ω → B) (K : ℝ) where
  first : ℕ
  last : ℕ
  anchor : Ω → A
  fits : first ≤ last
  length : last ≤ J
  early : ∀ i < first, Refines (V (i+1)) (V i)
  debt : ∀ i < last, Refines (V (i+1)) (V i) ∨ Refines anchor (Y (i+1))
  initial : branching (bundle f anchor) Yd K
  overshoot : branching Vd (V last) K
  first_loss : branching (joint f Y V first) Yd K
  last_loss : branching (joint f Y V last) Yu K

theorem stop_lower {W : Type*} [Fintype W] {K H : ℝ} (Q : Law Ω)
    (f : Ω → F) (Y : ℕ → Ω → A) (V : ℕ → Ω → B) (Y₀ : Ω → W)
    {u : ℕ} (hn : 0 ≤ K) (hh : 0 ≤ H)
    (hd : branching (joint f Y V u) Y₀ K)
    (hr : branching f (joint f Y V 0) H) :
    givenH Q f Y₀ - H - K ≤ increase Q (joint f Y V 0) (joint f Y V u) := by
  have hj := givenH_cap Q hn hd
  have he := givenH_cap Q hh hr
  have ha : Refines (bundle f Y₀) (bundle (joint f Y V u) Y₀) :=
    bundle_ref (joint_base _ _ _ _) (self_ref _)
  rw [givenH_eq Q (joint_base _ _ _ _)] at he
  unfold givenH increase at *
  linarith only [hj,he,entropy_le Q ha]

end IrregularPins
