import CutOverlaps.HistoryGatePrice

/-! For a fixed selector, the three components are independently
sampled. Taking the middle component last realizes the intended law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment} (r : Tail.Draw G)


def rotate : (r.A × r.A) × r.A ≃ r.A × r.A × r.A where
  toFun z := (z.1.1,z.2,z.1.2)
  invFun z := ((z.1,z.2.2),z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (bridge : Bool × Fin J → Piece G)

theorem triple_batch (h : Batch D n k a c r.ν r.piece)
    (size : ∀ s, Tail.charge D (bridge s) ≤ b) (s : Bool × Fin J) :
    Batch D n (3*k) a (3*c+b+toll D) ((r.ν.prod r.ν).prod r.ν)
      (fun z => triple r bridge s z.1 z.2) := by
  have p := (h.concat h).surround (bridge s) (Piece.empty G) (size s)
    (show Tail.charge D (Piece.empty G) ≤ toll D by rw [Tail.charge,empty_cost,zero_add])
  have base := h.concat p
  rw [show k+(k+k) = 3*k by omega,
    show c+(b+(c+c)+toll D) = 3*c+b+toll D by ring] at base
  refine base.reindex (rotate r) ?_ ?_
  · rintro ⟨⟨i,j⟩,u⟩
    simp only [rotate,Equiv.coe_fn_mk,prod_weight]
    ring
  rintro ⟨⟨i,j⟩,u⟩
  simp only [rotate,Equiv.coe_fn_mk,triple,Piece.empty_right]

def peel (M : ℕ) : (Ends r (M+1) × Middle r (M+1)) ≃
    ((r.A × r.A) × r.A) × (Ends r M × Middle r M) where
  toFun t := ((t.1 0,t.2 0),Fin.tail t.1,Fin.tail t.2)
  invFun u := (Fin.cons u.1.1 u.2.1,Fin.cons u.1.2 u.2.2)
  left_inv t := by simp only [Fin.cons_self_tail]
  right_inv u := by simp only [Fin.cons_zero,Fin.tail_cons]


theorem copies_step {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (s : Fin (M+1) → X) :
    (GroupGain.copies μ (M+1)).real {s} =
      μ.real {s 0} * (GroupGain.copies μ M).real {Fin.tail s} := by
  simp only [measureReal_def,GroupGain.copies,Measure.pi_singleton,
    Fin.prod_univ_succ,ENNReal.toReal_mul]
  rfl

theorem peel_weight (M : ℕ) (s : Ends r (M+1) × Middle r (M+1)) :
    ((endsLaw r (M+1)).prod (middleLaw r (M+1))).real {s} =
      (((r.ν.prod r.ν).prod r.ν).prod
        ((endsLaw r M).prod (middleLaw r M))).real {peel r M s} := by
  obtain ⟨u,v⟩ := s
  simp only [peel,Equiv.coe_fn_mk,endsLaw,middleLaw,prod_weight,copies_step]
  ring

end CutOverlaps.History.Gate
