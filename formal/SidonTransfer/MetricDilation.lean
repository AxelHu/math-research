import SidonTransfer.Allocation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-! Metric prime transfer: rounded-dilation geometry and the
Borel–Cantelli step. The harmonic analysis estimates from RH are
not part of this module. -/

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ENNReal

namespace SidonTransfer.MetricDilation

def roundedInt (s : ℝ) (a : ℤ) : ℤ := ⌊s*a⌋

theorem rounded_injective {s : ℝ} (hs : 1≤s) :
    Function.Injective (roundedInt s) := by
  have sm : StrictMono (roundedInt s) := by
    intro a b hab
    have h1 : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b by omega)
    have hmul : s*((a:ℝ)+1)≤s*b := mul_le_mul_of_nonneg_left h1 (by linarith)
    have e : s*a+1≤s*b := by linarith
    change ⌊s*a⌋<⌊s*b⌋
    have le : ⌊s*a+1⌋≤⌊s*b⌋ := Int.floor_mono e
    rw [Int.floor_add_one] at le
    omega
  exact sm.injective

/-- Removing the composite rounded values preserves the Sidon property. -/
theorem prime_subset_sidon (A : Set ℤ) (hA : Sidon (fun i : A => i.val))
    {s : ℝ} (hs : 2≤s) :
    Sidon (fun b : {n : ℤ // n ∈ (roundedInt s '' A) ∩ {m : ℤ | Nat.Prime m.toNat}} => b.val) := by
  intro u v w z he
  obtain ⟨a,ha,ea⟩ := u.property.1
  obtain ⟨b,hb,eb⟩ := v.property.1
  obtain ⟨c,hc,ec⟩ := w.property.1
  obtain ⟨d,hd,ed⟩ := z.property.1
  have h' : roundedInt s a+roundedInt s b=roundedInt s c+roundedInt s d := by
    rwa [ea,eb,ec,ed]
  rcases rounded hA hs ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ h' with h|h
  · exact Or.inl ⟨Subtype.ext (ea.symm.trans ((congrArg (roundedInt s) (congrArg Subtype.val h.1)).trans ec)),
        Subtype.ext (eb.symm.trans ((congrArg (roundedInt s) (congrArg Subtype.val h.2)).trans ed))⟩
  · exact Or.inr ⟨Subtype.ext (ea.symm.trans ((congrArg (roundedInt s) (congrArg Subtype.val h.1)).trans ed)),
        Subtype.ext (eb.symm.trans ((congrArg (roundedInt s) (congrArg Subtype.val h.2)).trans ec))⟩

/-- The cutoff in the paper admits at most one extra source label,
uniformly over real cutoffs. -/
theorem cutoff_extra_subsingleton {s x : ℝ} (hs : 1≤s) :
    Set.Subsingleton {a : ℤ | x<a ∧ (roundedInt s a : ℝ)≤s*x} := by
  intro a ha b hb
  change x < (a:ℝ) ∧ (roundedInt s a:ℝ)≤s*x at ha
  change x < (b:ℝ) ∧ (roundedInt s b:ℝ)≤s*x at hb
  have hr (n : ℤ) (h : (roundedInt s n:ℝ)≤s*x) : (n:ℝ)<x+1 := by
    have hfl : s*n<s*x+1 := (Int.lt_floor_add_one (s*n)).trans_le (by
      exact add_le_add_left h 1)
    by_contra! q
    have mul := mul_le_mul_of_nonneg_left q (show 0≤s by linarith)
    linarith
  have a1 := hr a ha.2
  have b1 := hr b hb.2
  rcases lt_trichotomy a b with ab|eq|ab
  · have hv : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b by omega)
    linarith [ha.1]
  · exact eq
  · have hv : (b:ℝ)+1≤a := by exact_mod_cast (show b+1≤a by omega)
    linarith [hb.1]

/-- If the nth label is at most exp(L), the main term is at least N/L.
Stated for a genuinely increasing sequence of positive integer labels. -/
theorem harmonic_label_lower (a : ℕ → ℤ) (ha : Monotone a) (h2 : ∀ n, 2≤a n)
    (N : ℕ) {L : ℝ} (hL : Real.log (a N:ℝ)≤L) :
    (N:ℝ)/L≤∑ j ∈ Finset.range N, (Real.log (a j:ℝ))⁻¹ := by
  have hp (j : ℕ) : 0<Real.log (a j:ℝ) := by
    apply Real.log_pos
    have c : (2:ℝ)≤a j := by exact_mod_cast h2 j
    linarith
  have hh : 0<L := (hp N).trans_le hL
  calc
    (N:ℝ)/L = ∑ _j ∈ Finset.range N, L⁻¹ := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have ji := ha (Finset.mem_range.mp hj).le
      have logLE : Real.log (a j:ℝ)≤Real.log (a N:ℝ) := by
        apply Real.log_le_log
        · exact_mod_cast (show 0<a j by have := h2 j; omega)
        · exact_mod_cast ji
      exact (inv_le_inv₀ hh (hp j)).mpr (logLE.trans hL)


/-- Square-integrable normalized errors on a sampled sequence go to zero
almost surely when their summed squares are integrable. No independence
is required. -/
theorem ae_tendsto_of_summable_squares {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n))
    (hs : (∑' n, ∫⁻ x, ENNReal.ofReal (|f n x|^2) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have aux (k : ℕ) : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, |f n x| < 1/(k+1:ℝ) := by
    let eps : ℝ := 1/(k+1:ℝ)
    have ep : 0<eps := by dsimp [eps]; positivity
    let t : ℝ≥0∞ := ENNReal.ofReal (eps^2)
    have tn : t≠0 := by simp [t, ep.ne']
    have ti : t≠∞ := ENNReal.ofReal_ne_top
    let E (n : ℕ) : Set Ω := {x | eps ≤ |f n x|}
    have bd (n : ℕ) : μ (E n) ≤ (∫⁻ x, ENNReal.ofReal (|f n x|^2) ∂μ)/t := by
      apply le_trans (measure_mono (show E n ⊆ {x | t≤ENNReal.ofReal (|f n x|^2)} from ?_))
      · exact meas_ge_le_lintegral_div (by fun_prop) tn ti
      · intro x hx
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ep.le hx 2)
    have sm : (∑' n, μ (E n)) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum bd)
      simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top hs (ENNReal.inv_ne_top.mpr tn)
    simpa only [E,Set.mem_setOf_eq,not_le,eps] using (ae_eventually_notMem sm)
  refine (ae_all_iff.mpr aux).mono fun x hx => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  exact eventually_atTop.mp ((hx k).mono fun n hn => by simpa [Real.dist_eq] using hn.trans hk)


/-- The manuscript's squeeze from arbitrarily fine grids to the entire
sequence. The grid can depend on the approximation precision. -/
theorem interpolate_monotone (z w : ℕ → ℝ) (hz : Monotone z) (hw : Monotone w)
    (wp : ∀ n, 0<w n)
    (grid : ∀ δ>0, ∃ k : ℕ→ℕ, StrictMono k ∧
      (∀ᶠ j in atTop, w (k (j+1)) ≤ (1+δ)*w (k j)) ∧
      Tendsto (fun j => z (k j)/w (k j)) atTop (𝓝 1)) :
    Tendsto (fun n => z n/w n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε/8) (1/4)
  have δp : 0<δ := lt_min (by positivity) (by norm_num)
  have δ1 : δ≤1/4 := min_le_right _ _
  have δe : δ≤ε/8 := min_le_left _ _
  obtain ⟨k,hk,hstep,hclose⟩ := grid δ δp
  have he : ∀ᶠ j in atTop, |z (k j)/w (k j)-1|<δ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_atTop.mp hclose δ δp |> eventually_atTop.mpr)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hstep.and he)
  refine ⟨k K,fun n hn => ?_⟩
  have ex : ∃ j, n<k j := ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self n) (hk.id_le (n+1))⟩
  let i := Nat.find ex
  have hi : n<k i := Nat.find_spec ex
  have Ki : K < i := by
    by_contra! no
    exact hi.not_ge ((hk.monotone no).trans hn)
  let j := i-1
  have ji : j+1=i := by dsimp [j]; omega
  have jK : K≤j := by dsimp [j]; omega
  have jn : k j≤n := by
    have jj : j < Nat.find ex := by dsimp [j]; omega
    exact le_of_not_gt (Nat.find_min ex jj)
  have ni : n≤k (j+1) := by simpa only [ji] using hi.le
  have s := (hK j jK).1
  have l := (abs_lt.mp (hK j jK).2).1
  have u := (abs_lt.mp (hK (j+1) (by omega)).2).2
  have lo : (1-δ)*w (k j)≤ z n := by
    apply le_trans _ (hz jn)
    apply (le_div_iff₀ (wp _)).mp
    linarith
  have up : z n ≤ (1+δ)*w (k (j+1)) := by
    apply (hz ni).trans
    apply (div_le_iff₀ (wp _)).mp
    linarith
  have gap : w n ≤ (1+δ)*w (k j) := (hw ni).trans s
  have lbound : (1-2*δ)*w n ≤ z n := by
    have m := mul_le_mul_of_nonneg_left gap (show 0≤1-2*δ by linarith)
    calc
      _ ≤ (1-2*δ)*((1+δ)*w (k j)) := m
      _ ≤ (1-δ)*w (k j) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ]) (wp _).le
      _ ≤ _ := lo
  have ubound : z n≤(1+3*δ)*w n := by
    calc
      _ ≤ _ := up
      _ ≤ (1+δ)*((1+δ)*w (k j)) := mul_le_mul_of_nonneg_left s (by linarith)
      _ ≤ (1+3*δ)*w (k j) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [mul_nonneg δp.le (show 0≤1-δ by linarith)]) (wp _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw jn) (by linarith)
  rw [Real.dist_eq,abs_lt]
  have lb := (le_div_iff₀ (wp n)).mpr lbound
  have ub := (div_le_iff₀ (wp n)).mpr ubound
  constructor <;> linarith


/-- The explicit manuscript normalizer and integer-part prime count,
with N indexing the last included label rather than the length. -/
def primeMass (a : ℕ→ℤ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), (Real.log (a j:ℝ))⁻¹

def primeCount (a : ℕ→ℤ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), if Nat.Prime (roundedInt x (a j)).toNat then 1 else 0

theorem primeCount_measurable (a : ℕ→ℤ) (N : ℕ) : Measurable (primeCount a N) := by
  unfold primeCount
  apply Finset.measurable_sum
  intro j _
  exact (measurable_of_countable (fun t : ℤ => if Nat.Prime t.toNat then (1:ℝ) else 0)).comp
    (Int.measurable_floor.comp (measurable_id.mul_const (a j:ℝ)))

/-- The normalized prime counts converge almost surely under an explicit
squared-error hypothesis at geometric scales. Counts are those in the
paper, not abstract indicator functions or a modified smoothing target.
The hypothesis is stronger than a bound for a fixed smooth majorant;
here the analytic/smoothing steps establishing the hypothesis are not
claimed. -/
theorem rounded_prime_metric_from_grids (μ : Measure ℝ) (a : ℕ→ℤ) (a2 : ∀ j, 2≤a j)
    (grid : ∀ m : ℕ, ∃ k : ℕ→ℕ, StrictMono k ∧
      (∀ᶠ j in atTop, primeMass a (k (j+1)) ≤ (1+1/(m+1:ℝ))*primeMass a (k j)) ∧
      (∑' j, ∫⁻ x, ENNReal.ofReal (|primeCount a (k j) x/primeMass a (k j)-1|^2) ∂μ)≠∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n => primeCount a n x/primeMass a n) atTop (𝓝 1) := by
  have pos (j : ℕ) : 0<(Real.log (a j:ℝ))⁻¹ := by
    apply inv_pos.mpr
    apply Real.log_pos
    have q : (2:ℝ)≤a j := by exact_mod_cast a2 j
    linarith
  have wp (n : ℕ) : 0<primeMass a n := by
    apply Finset.sum_pos (fun j _ => pos j)
    exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have wm : Monotone (primeMass a) := by
    intro i j h
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
    intro q _ _
    exact (pos q).le
  have zm (x : ℝ) : Monotone (fun n => primeCount a n x) := by
    intro i j h
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
    intro q _ _
    split_ifs <;> norm_num
  choose k hk hs hf using grid
  have sub (m : ℕ) : ∀ᵐ x ∂μ,
      Tendsto (fun j => primeCount a (k m j) x/primeMass a (k m j)) atTop (𝓝 1) := by
    have err := ae_tendsto_of_summable_squares μ
      (fun j x => primeCount a (k m j) x/primeMass a (k m j)-1)
      (fun j => ((primeCount_measurable a _).div_const _).sub_const _) (hf m)
    filter_upwards [err] with x hx
    have u := hx.add_const (1:ℝ)
    simpa only [sub_add_cancel,zero_add] using u
  filter_upwards [ae_all_iff.mpr sub] with x hx
  apply interpolate_monotone _ _ (zm x) wm wp
  intro δ hd
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hd
  refine ⟨k m,hk m,(hs m).mono (fun n hn => hn.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right hm.le 1) (wp _).le)),hx m⟩

end SidonTransfer.MetricDilation
