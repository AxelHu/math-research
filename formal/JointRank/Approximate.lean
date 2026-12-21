import JointRank.Split
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative annular estimates from linear evaluations

A uniform finite choice of input and output vectors gives one constant C.
A peak of size at least a*2^L only requires a fixed number of final layers
to be treated without the strict rank condition.
-/

open Finset Module Submodule

noncomputable section

namespace JointRank

variable {K E X A : Type*} [NormedField K] [AddCommGroup E] [Module K E]
  [AddCommGroup X] [Module K X] [Fintype A]
  [FiniteDimensional K E] [FiniteDimensional K X]
  {V : A → Submodule K E} {T : X →ₗ[K] E} {G : A → Set E} {H : Set E} {C : ℝ}

/-- The test constant covers all input images, all output vectors and any
additional prescribed finite set of peak witnesses, before u is given. -/
theorem uniform_tests (T : X →ₗ[K] E) (hg : ∀ i, V i ≤ span K (G i))
    {P : Set E} (hP : P.Finite) :
    ∃ (H : Set E) (C : ℝ), H.Finite ∧ P ⊆ H ∧ TestBound V G H C ∧
      ∀ u : A → ℝ, ∃ (B : Set X) (F : Set E), T '' B ⊆ H ∧ F ⊆ H ∧
        Adapted (flagSet (inputTable V T) u) B ∧ Adapted (flagSet (outputTable V) u) F := by
  obtain ⟨G₁, G₂, hg₁, hg₂, h⟩ := common_bases V T
  let H := P ∪ G₂ ∪ T '' G₁
  have hf : H.Finite := (hP.union hg₂).union (hg₁.image T)
  obtain ⟨C, hc⟩ := testBound_exists hg hf
  refine ⟨H, C, hf, fun _ hx => Or.inl (Or.inl hx), hc, ?_⟩
  intro u
  obtain ⟨B, F, hb, hf', hB, hF⟩ := h u
  exact ⟨B, F, fun _ hx => Or.inr (Set.image_mono hb hx),
    fun _ hx => Or.inl (Or.inr (hf' hx)), hB, hF⟩

section Approximate

variable [DecidableEq A] {B : Set X} {F : Set E} [Fintype B] [Fintype F]
  {u : A → ℝ} {L R : ℝ} {ξ : E →ₗ[K] K}

/-- A peak at an intermediate threshold suffices for the two-interval
estimate on the common bases themselves. -/
theorem TestBound.basis_two_intervals (hc : TestBound V G H C)
    (hB : Adapted (flagSet (inputTable V T) u) B)
    (hF : Adapted (flagSet (outputTable V) u) F) (t : ℝ) (s : A → ℝ)
    (hR : 0 ≤ R) (hRL : R ≤ L) (hu : ∀ i, u i ∈ Set.Icc 0 L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (htest : ∀ i, u i < R → ∀ g ∈ G i, ‖ξ g‖ ≤ δ)
    (hpeak : ∃ y ∈ H, C * δ < ‖ξ y‖) :
    ∃ hne : (annular (finrank K E) (partialRank V)).Nonempty,
      R * (annular (finrank K E) (partialRank V)).inf' hne
        (charge (finrank K X) t s (partialRank V) (jointRank V T)) +
      (L - R) * (subsets A).inf' (subsets_nonempty A)
        (charge (finrank K X) t s (partialRank V) (jointRank V T)) ≤
        realPaid (basisWidth (inputTable V T) u L B) (basisWidth (outputTable V) u L F)
          t s u L (realCut (basisWidth (inputTable V T) u L B) t L) := by
  have hproper := hc.proper (realRemoved u R) ξ hδ
    (fun i hi => htest i (mem_filter.mp hi).2) hpeak
  have hne : (annular (finrank K E) (partialRank V)).Nonempty :=
    ⟨realRemoved u R, (mem_annular _ _ _).mpr hproper⟩
  have hf : ∀ x, x ∈ Set.Ioc 0 R → realRemoved u x ∈ annular (finrank K E) (partialRank V) :=
    fun x hx => (mem_annular _ _ _).mpr
      ((partialRank_mono V (realRemoved_mono u hx.2)).trans_lt hproper)
  have hL := hR.trans hRL
  have h := two_interval_bound t s hR hRL (fun i => (basisWidth_bounds _ u hL B i).1)
    (basisWidth_bounds _ u hL F) hu (basis_flag hB hF L) hne (subsets_nonempty A)
    hf (fun _ _ => mem_subsets _)
  rw [hB.card] at h
  exact ⟨hne, h⟩

end Approximate

theorem dyadic_gap_exists (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ d : ℕ, C < a * 2 ^ d := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (C / a) (one_lt_two : (1 : ℝ) < 2)
  exact ⟨d, by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hd⟩

theorem dyadic_separation {a L : ℝ} {d : ℕ} (hd : C < a * 2 ^ d) :
    C * (2 : ℝ) ^ (L - d) < a * 2 ^ L := by
  have hp := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 from zero_lt_two) (L - d)
  calc
    _ < (a * 2 ^ d) * (2 : ℝ) ^ (L - d) := mul_lt_mul_of_pos_right hd hp
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add zero_lt_two,
        add_sub_cancel]

section Dyadic

variable [DecidableEq A] {B : Set X} {F : Set E} [Fintype B] [Fintype F]
  {u : A → ℝ} {L : ℝ} {ξ : E →ₗ[K] K}

/-- Each extra layer beyond the fixed gap pays the annular rate. All
layers in the gap still pay the unrestricted rate. The fees may be signed. -/
theorem TestBound.dyadic_annular (hc : TestBound V G H C)
    (hB : Adapted (flagSet (inputTable V T) u) B)
    (hF : Adapted (flagSet (outputTable V) u) F) (t : ℝ) (s : A → ℝ)
    {a : ℝ} {d : ℕ} (hd : C < a * 2 ^ d) (hdL : (d : ℝ) ≤ L)
    (hu : ∀ i, u i ∈ Set.Icc 0 L)
    (htest : ∀ i, u i < L → ∀ g ∈ G i, ‖ξ g‖ ≤ (2 : ℝ) ^ u i)
    (hpeak : ∃ y ∈ H, a * (2 : ℝ) ^ L ≤ ‖ξ y‖) :
    ∃ hne : (annular (finrank K E) (partialRank V)).Nonempty,
      (L - d) * (annular (finrank K E) (partialRank V)).inf' hne
        (charge (finrank K X) t s (partialRank V) (jointRank V T)) +
      d * (subsets A).inf' (subsets_nonempty A)
        (charge (finrank K X) t s (partialRank V) (jointRank V T)) ≤
        realPaid (basisWidth (inputTable V T) u L B) (basisWidth (outputTable V) u L F)
          t s u L (realCut (basisWidth (inputTable V T) u L B) t L) := by
  have hRL := sub_le_self L (Nat.cast_nonneg d)
  have hs : ∀ i, u i < L - d → ∀ g ∈ G i, ‖ξ g‖ ≤ (2 : ℝ) ^ (L - d) := by
    intro i hi g hg
    exact (htest i (hi.trans_le hRL) g hg).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two hi.le)
  obtain ⟨y, hy, hpeak'⟩ := hpeak
  have h := hc.basis_two_intervals hB hF t s (sub_nonneg.mpr hdL) hRL hu
    (Real.rpow_pos_of_pos zero_lt_two (L - d)).le hs
    ⟨y, hy, (dyadic_separation hd).trans_le hpeak'⟩
  rw [sub_sub_cancel] at h
  exact h

omit [FiniteDimensional K E] [FiniteDimensional K X] [DecidableEq A] [Fintype B] [Fintype F] in
/-- A single scaled evaluation constant serves all basis directions,
including those with the full terminal width. -/
theorem TestBound.dyadic_vectors (hc : TestBound V G H C)
    (hB : T '' B ⊆ H) (hF : F ⊆ H) (hL : 0 ≤ L)
    (htest : ∀ i, u i < L → ∀ g ∈ G i, ‖ξ g‖ ≤ (2 : ℝ) ^ u i)
    (htop : ∀ y ∈ H, ‖ξ y‖ ≤ C * (2 : ℝ) ^ L) :
    (∀ v : B, ‖ξ (T (v : X))‖ ≤ C * (2 : ℝ) ^ basisWidth (inputTable V T) u L B v) ∧
    (∀ v : F, ‖ξ (v : E)‖ ≤ C * (2 : ℝ) ^ basisWidth (outputTable V) u L F v) := by
  have hf : Monotone (fun x : ℝ => (2 : ℝ) ^ x) :=
    fun _ _ h => Real.rpow_le_rpow_of_exponent_le one_le_two h
  have h0 := (Real.rpow_pos_of_pos (show (0 : ℝ) < 2 from zero_lt_two) 0).le
  exact ⟨fun v => hc.input_at_width T hB v hL hf h0 htest htop,
    fun v => hc.output_at_width hF v hL hf h0 htest htop⟩

end Dyadic

omit [FiniteDimensional K E] [Fintype A] in
/-- An a priori upper estimate at the terminal scale can be absorbed
before choosing the fixed gap. -/
theorem TestBound.enlarge (hc : TestBound V G H C) {D : ℝ} (hCD : C ≤ D) :
    TestBound V G H D := by
  refine ⟨hc.one_le.trans hCD, ?_⟩
  intro J y hy hm ξ δ hδ ht
  exact (hc.estimate J y hy hm ξ δ hδ ht).trans (mul_le_mul_of_nonneg_right hCD hδ)

end JointRank
