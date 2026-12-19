import PeakFlat.Bridge.SquareError
import PeakFlat.Bridge.HankelBound

/-! Exponential convergence to integers, proved without a classification
of Pisot tuples. The hypothesis on f is exactly finite rank of its shifts. -/

noncomputable section
namespace PeakBridge
open Filter Topology Finset

theorem shifted_defect (f : ℕ → ℝ) {d : ℕ} (c : Fin d → ℝ) (N n : ℕ) :
    defect (translateSeq f N) c n = defect f c (n+N) := by
  unfold defect combine translateSeq
  simp only [Nat.add_right_comm n _ N]

theorem integer_shifts_eventually {a : ℕ → ℤ} {q C : ℝ} (hq : 1 ≤ q)
    (hC : 0 ≤ C) (ha : ∀ n, |(a n:ℝ)| ≤ C*q^n)
    {d : ℕ} {c : Fin d → ℝ} (hd : SquareSum (defect (fun n => (a n:ℝ)) c)) :
    ∃ N, FiniteShifts (translateSeq (fun n => (a n:ℝ)) N) := by
  have hp := zero_lt_one.trans_le hq
  let R := 2*q^2
  let δ := (1/2:ℝ)/R^d
  have hR : 0 < R := by unfold R; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : R^d*δ < 1 := by
    rw [show R^d*δ = 1/2 by unfold δ; field_simp]
    norm_num
  obtain ⟨N,hN⟩ := hd.small_windows hδ
  let a' := fun n => a (n+N)
  have ha' (n : ℕ) : |(a' n:ℝ)| ≤ (C*q^N)*q^n :=
    (ha (n+N)).trans_eq (by rw [pow_add]; ring)
  have hh : ∀ᶠ n : ℕ in atTop, (hankel (fun i => (a' i:ℝ)) n).det = 0 := by
    apply small_residual_singular a' hq (by positivity) ha' c hδ hsmall
    intro k n
    change (∑ i : Fin n, |defect (translateSeq (fun i => (a i:ℝ)) N) c (i.val+k)|^2) ≤ δ^2
    simp only [shifted_defect,Nat.add_assoc]
    exact hN (k+N) (by omega) n
  obtain ⟨_,_,hrec⟩ := hankel_recurrence hh
  exact ⟨N,solution_finite_shifts hrec⟩

theorem rounding_error_geometric {f : ℕ → ℝ} (hf : FiniteShifts f)
    (hs : Summable (fun n => |f n-(round (f n):ℝ)|^2)) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, |f n-(round (f n):ℝ)| ≤ C*q^n := by
  let a (n : ℕ) := round (f n)
  let e (n : ℕ) := f n-(a n:ℝ)
  obtain ⟨⟨d,c⟩,hrec⟩ := hf.recurrence
  have he : SquareSum e := hs
  have hu : SquareSum (defect (fun n => (a n:ℝ)) c) := SquareSum.residual hrec he
  obtain ⟨q,C,hq,hC,ha⟩ := round_growth hf
  obtain ⟨N,hN⟩ := integer_shifts_eventually hq hC ha hu
  have hE : FiniteShifts (translateSeq e N) := (hf.shift N).sub hN
  have ht : Tendsto (translateSeq e N) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N).mpr (null_of_square_summable hs)
  obtain ⟨r,B,hr,hr',hB,H⟩ := hE.geometric ht
  refine ⟨r,B/r^N,hr,hr',by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have h' := H (n-N)
  rw [translateSeq,Nat.sub_add_cancel hn] at h'
  refine h'.trans_eq ?_
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_assoc,← pow_add,Nat.sub_add_cancel hn]

end PeakBridge
