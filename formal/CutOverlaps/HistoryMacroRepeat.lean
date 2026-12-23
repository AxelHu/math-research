import CutOverlaps.HistoryMacroRows

/-! A concatenation of p packets has an accumulated discrepancy
linear in p. The full original packet law is preserved. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

open Profile
variable (r : Original G q)

theorem row_one (pos : 0 ≤ δ) (h : Good D J δ n c c q.ν r.piece) :
    Good D J δ (1*n) (1*c) (1*(2*c)) (Clock.row q 1) r.row := by
  letI := ThreeSegment.row_prob q 1
  simp only [one_mul]
  apply Good.weaken (i := c) _ pos le_rfl (by omega)
  refine h.reindex (letter q.A).symm ?_ ?_
  · intro w
    simpa only [Equiv.apply_symm_apply] using letter_weight q ((letter q.A).symm w)
  intro w
  simpa only [Equiv.apply_symm_apply] using letter_read r ((letter q.A).symm w)

theorem row_good (pos : 0 ≤ δ) (h : Good D J δ n c c q.ν r.piece)
    (p : ℕ) (hp : 0 < p) :
    Good D J δ (p*n) (p*c) (p*(2*c)) (Clock.row q p) r.row := by
  change 1 ≤ p at hp
  induction p,hp using Nat.le_induction with
  | base => exact row_one r pos h
  | succ p _ ih =>
    letI := ThreeSegment.row_prob q p
    letI := ThreeSegment.row_prob q (1+p)
    have g' := Good.concat pos h ih
    have t : Good D J δ ((1+p)*n) ((1+p)*c) ((1+p)*(2*c))
        (q.ν.prod (Clock.row q p)) (fun z => (r.piece z.1).join (r.row z.2)) := by
      rw [add_mul 1 p n,add_mul 1 p c,add_mul 1 p (2*c),one_mul,one_mul,one_mul,two_mul c]
      simpa only [two_mul] using g'
    let f := ((Equiv.prodCongr (letter q.A) (Equiv.refl (Word q.A p))).trans (seam q.A 1 p))
    rw [Nat.add_comm p 1]
    refine t.reindex f.symm ?_ ?_
    · intro w
      obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective w
      rw [Equiv.symm_apply_apply,prod_weight]
      change (Clock.row q (1+p)).real {seam q.A 1 p (letter q.A x,y)} = _
      rw [seam_weight,letter_weight]
    intro w
    obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective w
    rw [Equiv.symm_apply_apply]
    change r.row (seam q.A 1 p (letter q.A x,y)) = _
    rw [seam_read,letter_read]

end CutOverlaps.History.Macro
