module

public import PriceProfile.Rectangle

/-!
# The alternating filter on a cycle

A proper nonempty set on a cycle has an edge leaving it. At such an
edge an upper endpoint meets the adjacent lower endpoint. The same
observation applies when a register is handed to its successor.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Finset Function

variable {ι : Type*}

def Cycle (next : ι → ι) : Prop := ∀ i j, ∃ n : ℕ, next^[n] i = j

open Fin.CommRing in
theorem fin_cycle (m : ℕ) [NeZero m] : Cycle (fun i : Fin m => i + 1) := by
  intro i j
  have he (n : ℕ) : (fun k : Fin m => k + 1)^[n] i = i + (n : Fin m) := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',ih,Nat.cast_succ,add_assoc]
  exact ⟨(j-i).val,by rw [he,Fin.cast_val_eq_self,add_sub_cancel]⟩

/-- Signs are indexed by the number of selected positions. -/
def alternating (s : Finset ι) (w : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ s.powerset, (-1 : ℝ)^A.card * w A

theorem alternating_sub (s : Finset ι) (w v : Finset ι → ℝ) :
    alternating s (fun A => w A - v A) = alternating s w - alternating s v := by
  simp only [alternating,mul_sub,sum_sub_distrib]

variable [DecidableEq ι]

theorem alternating_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (w : Finset ι → ℝ) :
    alternating (insert i s) w =
      alternating s w - alternating s (fun A => w (insert i A)) := by
  unfold alternating
  rw [sum_powerset_insert hi,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun A hA => ?_
  have hn : i ∉ A := fun h => hi (mem_powerset.mp hA h)
  rw [card_insert_of_notMem hn,pow_succ,mul_neg_one,neg_mul]

/-- A coordinate on which the summand does not depend kills the filter. -/
theorem alternating_unused {s : Finset ι} {i : ι} (hi : i ∈ s)
    {w : Finset ι → ℝ} (hw : ∀ A, w (insert i A) = w A) :
    alternating s w = 0 := by
  have h := alternating_insert (notMem_erase i s) w
  rw [insert_erase hi] at h
  simp only [hw,sub_self] at h
  exact h

variable [Fintype ι] {next : ι → ι}

omit [DecidableEq ι] in
theorem Cycle.exit (hc : Cycle next) {A : Finset ι} (hne : A ≠ ∅) (hp : A ≠ univ) :
    ∃ i ∈ A, next i ∉ A := by
  by_contra! hn
  obtain ⟨a,ha⟩ := nonempty_of_ne_empty hne
  apply hp
  apply eq_univ_iff_forall.mpr
  intro b
  obtain ⟨n,rfl⟩ := hc a b
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [iterate_succ_apply']
    exact hn _ ih

variable [Nonempty ι]

theorem alternating_ends (w : Finset ι → ℝ)
    (hw : ∀ A, A ≠ ∅ → A ≠ univ → w A = 0) :
    alternating univ w = w ∅ + (-1 : ℝ)^(Fintype.card ι) * w univ := by
  have h₀ : (∅ : Finset ι) ∈ univ.powerset := mem_powerset.mpr (empty_subset _)
  have h₁ : (univ : Finset ι) ∈ univ.powerset.erase ∅ :=
    mem_erase.mpr ⟨univ_nonempty.ne_empty,mem_powerset.mpr (Subset.rfl)⟩
  rw [alternating,← add_sum_erase _ _ h₀,sum_eq_single_of_mem univ h₁]
  · simp
  intro A hA hn
  rw [hw A (mem_erase.mp hA).1 hn,mul_zero]

/-- Both homogeneous choices have positive sign in even dimension. -/
theorem Cycle.double (hc : Cycle next) (hm : Even (Fintype.card ι))
    (w : Finset ι → ℝ) (hshift : w univ = w ∅)
    (hzero : ∀ A i, i ∈ A → next i ∉ A → w A = 0) :
    alternating univ w = 2 * w ∅ := by
  rw [alternating_ends w,hm.neg_one_pow,hshift,one_mul,two_mul]
  intro A h₀ h₁
  obtain ⟨i,hi,hn⟩ := hc.exit h₀ h₁
  exact hzero A i hi hn

end PhasePrices.Profile
