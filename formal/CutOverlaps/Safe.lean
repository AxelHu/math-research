import CutOverlaps.Peak

/-!
# One set for all sample lengths

A failure of either bound at any length is paid for once. In particular
no lower bound on the sample length or ergodicity is needed here.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {T : Ω → Ω} {B : Set Ω} {c : ℝ}

def within (T : Ω → Ω) (f : Ω → ℝ) (c : ℝ) : Set Ω :=
  {x | ∀ n : ℕ, (∑ i ∈ range n, f (T^[i] x)) ≤ n*c}

lemma within_measurable (mT : Measurable T) (mf : Measurable f) (c : ℝ) :
    MeasurableSet (within T f c) := by
  unfold within
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun n =>
    measurableSet_le ((range n).measurable_fun_sum
      fun i _ => mf.comp (mT.iterate i)) measurable_const

theorem within_tail (hT : MeasurePreserving T μ μ)
    (hm : Measurable f) (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (hc : 0 < c) :
    μ.real (within T f c)ᶜ ≤ (∫ x, f x ∂μ) / c := by
  refine le_trans (measureReal_mono ?_) (maximal_weak hT hm hi hn hc)
  intro x hx
  change ¬ ∀ n : ℕ, (∑ i ∈ range n, f (T^[i] x)) ≤ n*c at hx
  push Not at hx
  obtain ⟨n,lt⟩ := hx
  refine ⟨n,?_,lt⟩
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at lt

lemma within_sites {x : Ω} (a : x ∈ within T (bit B) (1/4)) (n : ℕ) :
    ∃ good : Finset (Fin n), 3*n ≤ 4*good.card ∧ ∀ i ∈ good, T^[i.val] x ∉ B := by
  classical
  let P : Fin n → Prop := fun i => T^[i.val] x ∈ B
  let bad := univ.filter P
  have eq : (∑ i ∈ range n, bit B (T^[i] x)) = (bad.card : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => bit B (T^[i] x)) n]
    refine Eq.trans ?_ (sum_boole (R := ℝ) P univ)
    refine sum_congr rfl ?_
    intro i _
    by_cases b : T^[i.val] x ∈ B <;> simp [P,bit,b]
  have few : 4*bad.card ≤ n := by
    have le := a n
    rw [eq] at le
    have aux : 4*(bad.card:ℝ) ≤ n := by linarith
    exact_mod_cast aux
  have tot := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ,Fintype.card_fin] at tot
  refine ⟨univ.filter fun i => ¬ P i,?_,fun _ hi => (mem_filter.mp hi).2⟩
  unfold bad at few
  omega

def safe (T : Ω → Ω) (f : Ω → ℝ) (B : Set Ω) (c : ℝ) :=
  within T f c ∩ within T (bit B) (1/4)

theorem safe_tail (hT : MeasurePreserving T μ μ) (mf : Measurable f)
    (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (mb : MeasurableSet B) (hc : 0 < c) :
    μ.real (safe T f B c)ᶜ ≤ (∫ x, f x ∂μ) / c + 4*μ.real B := by
  rw [safe,Set.compl_inter]
  have le := within_tail hT (bit_measurable mb) (bit_integrable μ mb) (bit_nonneg B)
    (show (0:ℝ) < 1/4 by norm_num)
  rw [bit_mean μ mb] at le
  refine (measureReal_union_le _ _).trans (add_le_add
    (within_tail hT mf hi hn hc) ?_)
  linarith

end CutOverlaps
