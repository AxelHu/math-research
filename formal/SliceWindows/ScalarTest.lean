import SliceWindows.Upper
import SliceWindows.FullScalar

/-!
# A single scalar observation before the absolute-deviation argument

We use the elementary information inequality I(B | A,Q) ≥ I(B | A) - I(Q | A).
At a fixed positive length m an estimate for one parent level i suffices.
We sum the costs over the triangle i ≤ m by writing m = i+d.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace SliceWindows

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Readout}
variable {δ a C t : ℝ} {b : ℕ → ℕ}

/-- The one-observation bound only needs the realization of an
information inequality, with no error tolerance or scale quantifiers. -/
structure JointReadout (x : Readout) (t : ℝ) : Prop where
  post_nonneg : ∀ n i, i < n → 0 ≤ x.post n i
  exactPrefix : ExactPrefix x.source t
  chain : ∀ n l : ℕ, 1 ≤ l → 2*l ≤ n →
    segment x.source l (n-2*l) - x.project l (n-l) ≤ segment (x.post n) l (n-2*l)

def ScalarTest (μ : Measure Ω) (X : Ω → Readout) (δ : ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ i m : ℕ, 1 ≤ m → μ.real {z | (1+δ)*m < (X z).project i m} ≤ C*Real.exp (-a*m)

def ScalarInput (μ : Measure Ω) (X : Ω → Readout) : Prop :=
  ∀ δ : ℝ, 0 < δ → Covered μ (fun ν => ScalarTest ν X δ)

theorem ScalarTest.ae_triangle (h : ScalarTest μ X δ) :
    ∀ᵐ z ∂μ, ∀ᶠ m : ℕ in atTop, ∀ i ≤ m, (X z).project i m ≤ (1+δ)*m := by
  obtain ⟨hfin,a,ha,C,hC,ht⟩ := h
  let E (p : ℕ × ℕ) : Set Ω :=
    {z | 1 ≤ p.1+p.2 ∧ (1+δ)*↑(p.1+p.2) < (X z).project p.1 (p.1+p.2)}
  have hg : Summable (fun m : ℕ => Real.exp (-a*m)) := by
    convert summable_geometric_of_lt_one (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.mpr (by linarith)) using 1
    ext m
    rw [mul_comm,Real.exp_nat_mul]
  have hs : Summable (fun p : ℕ × ℕ => μ.real (E p)) := by
    have hsum := (hg.mul_of_nonneg hg (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ hsum
    rintro ⟨i,d⟩
    dsimp only
    rw [← Real.exp_add, ← mul_add, ← Nat.cast_add]
    by_cases hm : 1 ≤ i+d
    · simpa only [E, hm, true_and] using ht i (i+d) hm
    · simp only [E,hm,false_and,Set.setOf_false,measureReal_empty]
      positivity
  have hf : (∑' p, μ (E p)) ≠ ∞ := by
    have heq : (fun p => μ (E p)) = fun p => ENNReal.ofReal (μ.real (E p)) :=
      funext fun _ => (ofReal_measureReal (μ := μ) (s := _) (by finiteness)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_finite_setOf_mem hf] with z hz
  obtain ⟨K,hK⟩ := (hz.image (fun p : ℕ × ℕ => p.1+p.2)).bddAbove
  filter_upwards [eventually_gt_atTop K] with m hm i hi
  by_contra! hfail
  have hmem : z ∈ E (i,m-i) := by
    simp only [E,Set.mem_setOf_eq,Nat.add_sub_of_le hi]
    exact ⟨by omega,hfail⟩
  exact (not_le_of_gt hm) (hK ⟨(i,m-i),hmem,Nat.add_sub_of_le hi⟩)

theorem ScalarInput.ae_scalar (h : ScalarInput μ X)
    (hj : ∀ᵐ z ∂μ, JointReadout (X z) t) : ∀ᵐ z ∂μ, ScalarBound (X z) := by
  have hq (k : ℕ) : ∀ᵐ z ∂μ, ∀ᶠ m : ℕ in atTop,
      ∀ i ≤ m, (X z).project i m ≤ (1+1/(k+1:ℝ))*m :=
    (h (1/(k+1:ℝ)) (by positivity)).ae fun _ hs => ScalarTest.ae_triangle hs
  filter_upwards [ae_all_iff.2 hq,hj] with z hz hjz δ hd
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hd
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hz k)
  filter_upwards [eventually_ge_atTop (2*M)] with n hn l hl hl'
  have hle : (X z).project l (n-l) ≤ (1+δ)*n := by
    refine (hM (n-l) (by omega) l (by omega)).trans ?_
    gcongr
    omega
  exact (sub_le_sub_left hle _).trans (hjz.chain n l hl hl')

theorem CostInput.ae_absolute (hc : CostInput μ X t 1) (hb : Admissible b)
    (ht : 1 ≤ t) (hr : ∀ᵐ z ∂μ, Ready (X z) t)
    (hj : ∀ᵐ z ∂μ, JointReadout (X z) t) (hs : ScalarInput μ X) :
    ∀ᵐ z ∂μ, UniformCost b (futureAbs (X z) (t-1)) := by
  have hu := hc.ae_upper hb.clipped (by linarith) zero_le_one le_rfl hr
  filter_upwards [hr,hj,hs.ae_scalar hj,hu] with z hrz hjz hsz huz
  have h : ScalarReady (X z) t :=
    ⟨hrz.1.source_nonneg,hjz.post_nonneg,hjz.exactPrefix,hsz⟩
  exact h.absolute ht huz

end SliceWindows
