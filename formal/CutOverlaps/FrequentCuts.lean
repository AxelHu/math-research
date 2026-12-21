import CutOverlaps.InteriorCut

/-! A common set of trajectories with few rejected endpoints in
every initial interval. At the remaining sites one can test all
finite histories against arbitrary future events. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Continuations

variable {A : Type*} [MeasurableSpace A] (p : Process A) {η ε θ : ℝ}

def Sparse (E : Set (Path A)) (η : ℝ) (x : Path A) :=
  ∀ n : ℕ, (∑ i ∈ Finset.range n, bit E (shift i x)) ≤ n*η

theorem sparse_set {E : Set (Path A)} (meas : MeasurableSet E) (a : 0 < η)
    (small : p.law.real E < ε*η) :
    ∃ G : Set (Path A), MeasurableSet G ∧ p.law.real Gᶜ < ε ∧ ∀ x ∈ G, Sparse E η x := by
  let B := exceptionalAverage (shift 1) (bit E) η
  have hT : MeasurePreserving (shift 1) p.law p.law := ⟨measurable_shift _,p.stationary _⟩
  have mass := maximal_cover hT (bit_measurable meas) (bit_integrable p.law meas) (bit_nonneg E) a
  rw [bit_mean p.law meas] at mass
  have mB : MeasurableSet B := average_measurable hT.measurable (bit_measurable meas) _
  refine ⟨Bᶜ,mB.compl,?_,?_⟩
  · rw [compl_compl]
    exact mass.trans_lt ((div_lt_iff₀ a).mpr small)
  intro x hx n
  cases n with
  | zero => simp
  | succ n =>
    have nonpos : peak (shift 1) (fun y => bit E y - η) (n+1) x ≤ 0 :=
      le_of_not_gt (fun pos => hx (mem_iUnion.mpr ⟨n,pos⟩))
    have est := (sum_le_peak (shift 1) (bit E) η (n+1) x).trans nonpos
    simpa only [shift_iterate,mul_one] using sub_nonpos.mp est

variable [MeasurableSingletonClass A] [Countable A]

theorem simultaneous (err : 0 < θ) (a : 0 < η) (prob : 0 < ε) :
    ∃ L H : ℝ, 1 ≤ L ∧ 1 ≤ H ∧
      ∃ E G : Set (Path A), MeasurableSet E ∧ MeasurableSet G ∧
        p.law.real E < ε*η ∧ p.law.real Gᶜ < ε ∧
        (∀ x ∉ E, Comparison p L H θ x) ∧ (∀ x ∈ G, Sparse E η x) := by
  obtain ⟨L,H,hL,hH,E,mE,eE,bounds⟩ := endpoints p err (mul_pos prob a)
  obtain ⟨G,mG,eG,often⟩ := sparse_set p mE a eE
  exact ⟨L,H,hL,hH,E,G,mE,mG,eE,eG,bounds,often⟩

end CutOverlaps.Continuations
