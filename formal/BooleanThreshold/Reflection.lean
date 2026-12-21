import BooleanThreshold.Fair

/-! Complementation of actual laws and of the unnormalized reference.
The large traces carry at least half of its nonconstant mass. -/

noncomputable section
namespace BooleanThreshold

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ ν : Weights ι} {p q : ℝ} {A : Finset ι}

def mirror (μ : Weights ι) (X : Finset ι) : ℝ := μ Xᶜ

def large (A X : Finset ι) : ℝ :=
  if A.card ≤ 2 * (A ∩ X).card then active A X else 0

theorem sum_complement (f : Finset ι → ℝ) : (∑ X, f Xᶜ) = ∑ X, f X :=
  Equiv.sum_comp (⟨fun X => Xᶜ, fun X => Xᶜ, compl_compl, compl_compl⟩ :
    Finset ι ≃ Finset ι) f

theorem empty_trace (A X : Finset ι) : A ∩ Xᶜ = ∅ ↔ A ∩ X = A := by
  rw [inter_eq_left]
  constructor
  · intro h i hi
    by_contra hix
    have hm : i ∈ A ∩ Xᶜ := mem_inter.mpr ⟨hi, mem_compl.mpr hix⟩
    rw [h] at hm
    exact notMem_empty _ hm
  · intro h
    ext i
    simp only [mem_inter, mem_compl, notMem_empty, iff_false]
    exact fun hi => hi.2 (h hi.1)

theorem full_trace (A X : Finset ι) : A ∩ Xᶜ = A ↔ A ∩ X = ∅ := by
  simpa only [compl_compl] using (empty_trace A Xᶜ).symm

theorem active_mirror (A X : Finset ι) : active A Xᶜ = active A X := by
  simp only [active, empty_trace, full_trace]
  split_ifs <;> rfl

theorem hit_mirror (ha : A.Nonempty) (X : Finset ι) :
    hit A X + hit A Xᶜ = 1 + active A X := by
  simp only [active, hit, empty_trace]
  by_cases h : A ∩ X = ∅
  · simp [h, (nonempty_iff_ne_empty.mp ha).symm]
  · rw [if_neg h, if_neg h]

theorem mirror_update (μ : Weights ι) : mirror (update μ) = update (mirror μ) := by
  funext Z
  change (∑ X, ∑ Y, μ X * μ Y * gate X Y Zᶜ) =
    ∑ X, ∑ Y, μ Xᶜ * μ Yᶜ * gate X Y Z
  rw [← sum_complement (fun X => ∑ Y, μ X * μ Y * gate X Y Zᶜ)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← sum_complement (fun Y => μ Xᶜ * μ Y * gate Xᶜ Y Zᶜ)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hc : ∀ B : Finset ι, Zᶜ = Bᶜ ↔ Z = B := by
    intro B
    exact ⟨fun h => by simpa only [compl_compl] using congrArg (fun x : Finset ι => xᶜ) h,
      fun h => by rw [h]⟩
  simp only [gate, ← compl_union, ← compl_inter, hc]
  ring

theorem mirror_orbit (μ : Weights ι) (n : ℕ) :
    mirror (orbit μ n) = orbit (mirror μ) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, orbit, mirror_update, ih]

theorem mirror_hit_mass (μ : Weights ι) (ha : A.Nonempty) :
    expect μ (hit A) + expect (mirror μ) (hit A) = (∑ X, μ X) + partialMass μ A := by
  unfold expect partialMass mirror
  rw [← sum_complement (fun X => μ Xᶜ * hit A X)]
  simp only [compl_compl, expect, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← mul_add, hit_mirror ha]
  ring

theorem Probability.partial_split (h : Probability μ) (p : ℝ) (ha : A.Nonempty) :
    partialMass μ A = excess μ p A + excess (mirror μ) (1-p) A := by
  have e := mirror_hit_mass μ ha
  rw [h.mass] at e
  unfold excess
  linarith only [e]

theorem singleton_mass (μ : Weights ι) (i : ι) : partialMass μ {i} = 0 := by
  apply Finset.sum_eq_zero
  intro X _
  rcases subset_singleton_iff.mp (show ({i} : Finset ι) ∩ X ⊆ {i} from inter_subset_left)
      with h|h <;> simp [active, h]

theorem Marginals.reflected (h : Marginals μ p) : Marginals (mirror μ) (1-p) := by
  have hm : Probability (mirror μ) :=
    ⟨fun X => h.nonneg Xᶜ, (sum_complement μ).trans h.mass⟩
  refine ⟨hm, fun i => ?_⟩
  have e := h.toProbability.partial_split p (singleton_nonempty i)
  rw [singleton_mass, h.zero_singleton, zero_add] at e
  exact sub_eq_zero.mp e.symm

theorem symmetric_mass (hs : mirror ν = ν) (ha : A.Nonempty) :
    partialMass ν A = 2 * excess ν ((∑ X, ν X)/2) A := by
  have e := mirror_hit_mass ν ha
  rw [hs] at e
  unfold excess
  linarith only [e]

theorem Reference.of_symmetric (ν : Weights ι) (hν : ∀ X, 0 ≤ ν X) (hs : mirror ν = ν)
    (hf : ∀ A : Finset ι, A.Nonempty → (∃ i, A = {i}) ∨ 2 ≤ partialMass ν A)
    (hb : ∀ A : Finset ι, A.Nonempty → loss ν ν A = partialMass ν A) :
    Reference ν ((∑ X, ν X)/2) := by
  refine ⟨hν, ?_, ?_, fun _ ha => symmetric_mass hs ha, fun A ha =>
    (hb A ha).trans (symmetric_mass hs ha)⟩
  · intro i
    have e := symmetric_mass hs (singleton_nonempty i)
    rw [singleton_mass] at e
    linarith
  · intro A ha
    rcases hf A ha with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith only [symmetric_mass hs ha, h])

theorem Reference.fair_total (hμ : Marginals μ (1/2)) (hν : Reference ν q)
    (n : ℕ) (ha : A.Nonempty) :
    partialMass (orbit μ n) A ≤ (2 / ((n:ℝ)+2)) * excess ν q A := by
  have hx := hν.fair hμ le_rfl n A ha
  have hy := hν.fair hμ.reflected (by norm_num) n A ha
  rw [(hμ.iterate n).toProbability.partial_split (1/2) ha, mirror_orbit]
  exact (add_le_add hx hy).trans (le_of_eq (by ring))

theorem large_pair (A X : Finset ι) : active A X ≤ large A X + large A Xᶜ := by
  have hc := Finset.card_union_le (A ∩ X) (A ∩ Xᶜ)
  rw [← inter_union_distrib_left, union_compl, inter_univ] at hc
  unfold large
  rw [active_mirror]
  have hp := (active_bounds A X).1
  split_ifs <;> first | linarith only [hp] | omega

theorem Reference.large_mass (hν : Reference ν q) (hs : mirror ν = ν) (ha : A.Nonempty) :
    excess ν q A ≤ expect ν (large A) := by
  have e : expect ν (large A) = ∑ X, ν X * large A Xᶜ := by
    rw [expect, ← sum_complement (fun X => ν X * large A X)]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [show ν Xᶜ = ν X from congrFun hs X]
  have h : partialMass ν A ≤ expect ν (large A) + expect ν (large A) := by
    conv_rhs => rhs; rw [e]
    rw [expect, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (large_pair A X) (hν.nonneg X)
  linarith only [h, hν.mass A ha]

end BooleanThreshold
