import EntropyIncrements.Variance.Law

/-!
# Bounded tests and limits of normalized finite means

A single logarithmic envelope suffices for means and squares. The
finite statistics need only be controlled on the retained labels.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

variable {α : Type*}

structure Exhaustion (α : Type*) where
  cells : ℕ → Finset α
  present : ∀ n, (cells n).Nonempty
  mono : Monotone cells
  covers : ∀ i, ∃ n, i ∈ cells n

namespace Exhaustion

variable (S : Exhaustion α)

theorem grows : Tendsto S.cells atTop atTop :=
  tendsto_finset_exhaustion S.cells S.mono S.covers

theorem eventually_mem (i : α) : ∀ᶠ n in atTop, i ∈ S.cells n := by
  obtain ⟨n,hn⟩ := S.covers i
  exact (eventually_ge_atTop n).mono fun _ h => S.mono h hn

def copies : Exhaustion (α × α) where
  cells n := S.cells n ×ˢ S.cells n
  present n := (S.present n).product (S.present n)
  mono _ _ h := product_subset_product (S.mono h) (S.mono h)
  covers p := ((S.eventually_mem p.1).and (S.eventually_mem p.2)).exists.imp
    (fun _ h => mem_product.mpr h)

end Exhaustion

namespace Law

variable (P : Law α) (S : Exhaustion α)

def mass (n : ℕ) := ∑ a ∈ S.cells n, P.p a

def cut (n : ℕ) (f : α → ℝ) :=
  (∑ a ∈ S.cells n, P.p a * f a) / P.mass S n

theorem mass_pos (n : ℕ) : 0 < P.mass S n :=
  sum_pos (fun i _ => P.pos i) (S.present n)

theorem mass_le (n : ℕ) : P.mass S n ≤ 1 :=
  (P.total.summable.sum_le_tsum _ (fun i _ => (P.pos i).le)).trans_eq P.total.tsum_eq

theorem mass_mono : Monotone (P.mass S) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (S.mono h) (fun i _ _ => (P.pos i).le)

theorem mass_limit : Tendsto (P.mass S) atTop (𝓝 1) :=
  (show Tendsto (fun s : Finset α => ∑ i ∈ s, P.p i) atTop (𝓝 1) from P.total).comp S.grows

theorem bounded_mean {f : α → ℝ} {r : ℝ} (hf : ∀ i, |f i| ≤ r) :
    Summable (fun i => P.p i * f i) := by
  refine P.bounded_sum (b := r) (fun i => ?_)
  unfold cap
  linarith only [hf i,P.log_nonpos i]

theorem limit_cut_fixed {f : α → ℝ} (hf : Summable (fun i => P.p i * f i)) :
    Tendsto (fun n => P.cut S n f) atTop (𝓝 (P.mean f)) := by
  have h : Tendsto (fun s : Finset α => ∑ i ∈ s, P.p i*f i) atTop (𝓝 (P.mean f)) :=
    hf.hasSum
  simpa only [div_one] using (h.comp S.grows).div (P.mass_limit S) one_ne_zero

theorem limit_cut {f : α → ℝ} {F : ℕ → α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (f i)))
    (hF : ∀ n i, i ∈ S.cells n → |F n i| ≤ P.cap b i) :
    Tendsto (fun n => P.cut S n (F n)) atTop (𝓝 (P.mean f)) := by
  classical
  let V := fun n i => if i ∈ S.cells n then P.p i * F n i else 0
  have hl (i : α) : Tendsto (fun n => V n i) atTop (𝓝 (P.p i * f i)) :=
    ((ht i).const_mul (P.p i)).congr' ((S.eventually_mem i).mono fun _ hi => (if_pos hi).symm)
  have hu (n : ℕ) (i : α) : ‖V n i‖ ≤ P.p i * P.cap b i := by
    by_cases hi : i ∈ S.cells n
    · rw [show V n i = _ from if_pos hi, Real.norm_eq_abs, abs_mul,abs_of_pos (P.pos i)]
      exact mul_le_mul_of_nonneg_left (hF n i hi) (P.pos i).le
    · rw [show V n i = 0 from if_neg hi,norm_zero]
      exact mul_nonneg (P.pos i).le (P.cap_pos hb i)
  have h := (tendsto_tsum_of_dominated_convergence (P.cap_sum b) hl
    (Eventually.of_forall hu)).div (P.mass_limit S) one_ne_zero
  rw [div_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∑' i, V n i) / P.mass S n = _
  rw [tsum_eq_sum (f := V n) (s := S.cells n) (fun i hi => if_neg hi)]
  exact congrArg (· / P.mass S n) (sum_congr rfl fun _ hi => if_pos hi)

theorem mean_limit {f : α → ℝ} {F : ℕ → α → ℝ} {b : ℝ}
    (ht : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (f i)))
    (hF : ∀ n i, |F n i| ≤ P.cap b i) :
    Tendsto (fun n => P.mean (F n)) atTop (𝓝 (P.mean f)) := by
  refine tendsto_tsum_of_dominated_convergence (P.cap_sum b)
    (fun i => (ht i).const_mul (P.p i)) (Eventually.of_forall fun n i => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (P.pos i)]
  exact mul_le_mul_of_nonneg_left (hF n i) (P.pos i).le

end Law

end EntropyIncrements.Gauss.Factors
