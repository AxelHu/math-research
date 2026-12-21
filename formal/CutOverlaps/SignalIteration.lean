import CutOverlaps.SignalChain

/-! A bounded number of bands, with stopping when the target
accuracy is reached. One common observation is used throughout. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal
open Cells Components

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M]
    {μ : Measure Ω} {X O R : Cells Ω} {F : Ω → M}
    {d s target β ε t : ℝ} {m : ℕ}

def Bands (μ : Measure Ω) (X O R : Cells Ω) (F : Ω → M) (s target d β ε : ℝ) : Prop :=
  ∀ P : Cells Ω, X.refines P → P.refines R → ∀ r : ℝ,
    target < r → r ≤ s → Resolves P F r → Tests μ X O P F (r*d/4) β ε

theorem Resolves.mono {r r' : ℝ} (h : Resolves R F r) (le : r ≤ r') : Resolves R F r' :=
  fun x y hit => (h x y hit).trans le

variable [IsProbabilityMeasure μ] [Nonempty Ω]

theorem iterate (h : X.refines R) (known : Knows X F) (initial : Resolves R F s)
    (test : Bands μ X O R F s target d β ε)
    (ps : 0 ≤ s) (pg : 0 ≤ target) (pd : 0 < d) (ld : d ≤ 1)
    (pt : 0 < t) (pb : 0 < β) (pm : 0 < m) (full : Lists X R m)
    (low : ε ≤ tolerance t / 2) (k : ℕ) :
    ∃ Y : Cells Ω, X.refines Y ∧ Y.refines R ∧ Resolves Y F (max target (s*d^k)) ∧
      entropy μ univ Y R ≤ k*fee μ X O R m β t := by
  induction k with
  | zero =>
    refine ⟨R,h,fun _ => Subset.rfl,initial.mono (by simp),?_⟩
    rw [Nat.cast_zero,zero_mul]
    have eq : R.pair R = R := absorbed (fun _ => Subset.rfl)
    simp only [entropy,score,eq,sub_self,integral_zero,le_refl]
  | succ k ih =>
    obtain ⟨P,hx,hp,level,bill⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul]
    rcases le_or_gt (s*d^k) target with done|more
    · rw [max_eq_left done] at level
      exact ⟨P,hx,hp,level.mono (le_max_left _ _),bill.trans
        (le_add_of_nonneg_right (fee_nonneg pt pb pm))⟩
    rw [max_eq_right more.le] at level
    have upper : s*d^k ≤ s :=
      mul_le_of_le_one_right ps (pow_le_one₀ pd.le ld)
    have now := (test P hx hp _ more upper level).weaken low
    have pr : 0 < s*d^k*d/4 := div_pos (mul_pos (pg.trans_lt more) pd) (by norm_num)
    obtain ⟨Y,py,yp,tight,price⟩ := step hx known now pr pt pb pm (full.weaken hp)
    refine ⟨Y,py,yp.trans hp,tight.mono ?_,?_⟩
    · apply le_trans _ (le_max_right _ _)
      rw [pow_succ]
      exact le_of_eq (by ring)
    · rw [add_comm]
      exact (charge μ hp Y).trans (add_le_add (price.trans (fee_mono hx hp pt pb pm)) bill)

end CutOverlaps.Signal
