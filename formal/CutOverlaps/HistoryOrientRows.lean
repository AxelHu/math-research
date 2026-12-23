import CutOverlaps.HistoryOrientMany

/-! The profile and the deterministic cost bounds of an entire row. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

open MobiusOverlaps.Cuts (Word)
open Macro (seam depth width)

variable (q : Pack A)

theorem row_one (pos : 0 ≤ δ) (h : Good d J δ n c c q.ν q.word) :
    Good d J δ (1*n) (1*c) (1*(2*c)) (q.roll 1) q.row := by
  simp only [one_mul]
  apply Good.weaken (j := c) _ pos le_rfl (by omega)
  refine h.reindex (Macro.letter q.R).symm ?_ ?_
  · intro w
    simpa only [Equiv.apply_symm_apply] using letter_weight q ((Macro.letter q.R).symm w)
  intro w
  simpa only [Equiv.apply_symm_apply] using letter_read q ((Macro.letter q.R).symm w)

theorem row_good (pos : 0 ≤ δ) (h : Good d J δ n c c q.ν q.word)
    (p : ℕ) (hp : 0 < p) :
    Good d J δ (p*n) (p*c) (p*(2*c)) (q.roll p) q.row := by
  change 1 ≤ p at hp
  induction p,hp using Nat.le_induction with
  | base => exact row_one q pos h
  | succ p _ ih =>
    have g' := Good.concat pos h ih
    have t : Good d J δ ((1+p)*n) ((1+p)*c) ((1+p)*(2*c))
        (q.ν.prod (q.roll p)) (fun z => q.word z.1 ++ q.row z.2) := by
      rw [add_mul 1 p n,add_mul 1 p c,add_mul 1 p (2*c),one_mul,one_mul,one_mul,two_mul c]
      simpa only [two_mul] using g'
    let f := ((Equiv.prodCongr (Macro.letter q.R) (Equiv.refl (Word q.R p))).trans (seam q.R 1 p))
    rw [Nat.add_comm p 1]
    refine t.reindex f.symm ?_ ?_
    · intro w
      obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective w
      rw [Equiv.symm_apply_apply,Split.prod_weight]
      change (q.roll (1+p)).real {seam q.R 1 p (Macro.letter q.R x,y)} = _
      rw [seam_weight,letter_weight]
    intro w
    obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective w
    rw [Equiv.symm_apply_apply]
    change q.row (seam q.R 1 p (Macro.letter q.R x,y)) = _
    rw [seam_read,letter_read]


theorem row_price (h : Good d J δ n c c q.ν q.word) (p : ℕ) (hp : 0 < p)
    (pos : 0 ≤ δ) (w : Word q.R p) :
    Shield.cost φ (q.row w) 0 ≤ p * (n + (c:ℝ)) := by
  have hi := (row_good q pos h p hp).high w
  refine (Split.upper d _ d.origin).trans ?_
  unfold Split.charge
  unfold Split.fee Split.tax at hi
  push_cast at hi
  linarith only [hi,Split.toll_nn d]

end CutOverlaps.History.Oriented
