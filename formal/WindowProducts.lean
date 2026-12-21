import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite resolution and sparse covering exceptions on the line

Finite steps in preprint 222.  All entropy and information arrays are in
bits.  The hypotheses on them isolate the analytic local test in the paper.
The conditioning labels for different insertions need not agree.  A single
row uses the same sampling interval and probabilities for all target levels.
-/

open Finset

noncomputable section

namespace WindowProducts

section Couplings

variable {Ω ι X P : Type*}

/-- A single selected exchange on the space of pairs of slot values.
Both the conditioning data and the selector must survive the exchange. -/
def selectedSwap (tag : Ω → Option ι) (flip : ι → Ω → Ω) (w : Ω) : Ω :=
  (tag w).elim w (fun i => flip i w)

lemma selectedSwap_involutive {tag : Ω → Option ι} {flip : ι → Ω → Ω}
    (stable : ∀ i w, tag w = some i → tag (flip i w) = some i)
    (inv : ∀ i, Function.Involutive (flip i)) :
    Function.Involutive (selectedSwap tag flip) := by
  intro w
  cases h : tag w with
  | none => simp [selectedSwap, h]
  | some i =>
    have h1 : selectedSwap tag flip w = flip i w := by simp [selectedSwap, h]
    rw [h1]
    simp [selectedSwap, stable i w h, inv i w]

/-- Equality against every function of the parameter and the original
output implies equality of both joint laws, hence conditional marginals. -/
theorem selectedSwap_law [Fintype Ω] (μ : Ω → ℝ) (data : Ω → P) (out : Ω → X)
    (tag : Ω → Option ι) (flip : ι → Ω → Ω)
    (stable : ∀ i w, tag w = some i → tag (flip i w) = some i)
    (inv : ∀ i, Function.Involutive (flip i))
    (weight : ∀ i w, tag w = some i → μ (flip i w) = μ w)
    (fixed : ∀ i w, tag w = some i → data (flip i w) = data w)
    (f : P → X → ℝ) :
    ∑ w, μ w * f (data w) (out (selectedSwap tag flip w)) =
      ∑ w, μ w * f (data w) (out w) := by
  let e := (selectedSwap_involutive stable inv).toPerm
  refine Fintype.sum_equiv e _ _ ?_
  intro w
  change _ = μ (selectedSwap tag flip w) *
    f (data (selectedSwap tag flip w)) (out (selectedSwap tag flip w))
  cases h : tag w with
  | none => simp [selectedSwap, h]
  | some i => simp [selectedSwap, h, weight i w h, fixed i w h]

/-- With a single successful coordinate exchanged, all remaining summands
cancel exactly, even if their signs depend on the padding. -/
theorem selectedSwap_difference [Fintype ι] (x : ι → Ω → ℝ)
    (tag : Ω → Option ι) (flip : ι → Ω → Ω)
    (other : ∀ i j w, tag w = some i → j ≠ i → x j (flip i w) = x j w)
    (w : Ω) (i : ι) (hi : tag w = some i) :
    (∑ j, x j (selectedSwap tag flip w)) - (∑ j, x j w) =
      x i (flip i w) - x i w := by
  have h1 : selectedSwap tag flip w = flip i w := by simp [selectedSwap, hi]
  rw [h1, ← sum_sub_distrib]
  exact Fintype.sum_eq_single i fun j hj => sub_eq_zero.mpr (other i j w hi hj)

theorem insert_signed (rv ρ rwrd Bv Bw d x c : ℝ)
    (hrv : rv ≠ 0) (hρ : ρ ≠ 0) (hrwrd : rwrd ≠ 0) :
    Bw + rwrd * (Bv + rv * (d + ρ * x)) =
      rwrd * (c + Bv + rv * d) + rwrd * rv * ρ *
        (x + (Bw / rwrd - c) / (ρ * rv)) := by
  field_simp
  ring

end Couplings

section Information

/-- The same finite list of padding times supplies useful pairs to
every shifted target. Only the bottom H₀ + i levels can be lost. -/
theorem schedule (p : ℕ → ℝ) (hp : ∀ h, 0 ≤ p h)
    (J : Finset ℕ) {η : ℝ} (hη : 0 ≤ η)
    {lo hi i g : ℕ} (levels : ∀ d ∈ J, d ≤ hi ∧ η ≤ p d)
    (enough : lo + i + g ≤ J.card) :
    (g : ℝ) * η ≤ ∑ h ∈ Icc lo hi, p (h + i) := by
  let S := J.filter (fun d => lo + i ≤ d)
  have cover : J ⊆ range (lo + i) ∪ S := by
    intro d hd
    by_cases e : lo + i ≤ d
    · exact mem_union_right _ (mem_filter.mpr ⟨hd, e⟩)
    · exact mem_union_left _ (mem_range.mpr (lt_of_not_ge e))
  have card : g ≤ S.card := by
    have h := (card_le_card cover).trans (card_union_le _ _)
    rw [card_range] at h
    omega
  have sub : S ⊆ (Icc lo hi).image (fun h => h + i) := by
    intro d hd
    obtain ⟨hd', hi'⟩ := mem_filter.mp hd
    have hmax := (levels d hd').1
    exact mem_image.mpr ⟨d - i, mem_Icc.mpr (by omega), by omega⟩
  calc
    (g : ℝ) * η ≤ (S.card : ℝ) * η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card) hη
    _ = ∑ _d ∈ S, η := by simp
    _ ≤ ∑ d ∈ S, p d := sum_le_sum fun d hd => (levels d (mem_filter.mp hd).1).2
    _ ≤ ∑ d ∈ (Icc lo hi).image (fun h => h + i), p d :=
      sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hp d)
    _ = ∑ h ∈ Icc lo hi, p (h + i) :=
      sum_image (fun x _ y _ h => Nat.add_right_cancel h)

/-- An exact identity for the multiplicities in overlapping information
increments, valid also when the strip is shorter than its width. -/
theorem sum_increments (f : ℕ → ℝ) (n d : ℕ) :
    ∑ j ∈ range n, (f (j+d) - f j) =
    ∑ i ∈ range d, (f (i+n) - f i) := by
  have h := sum_range_add f d n
  have h' := sum_range_add f n d
  have heq : (∑ x ∈ range d, f x) + (∑ x ∈ range n, f (x + d)) =
      (∑ x ∈ range n, f x) + (∑ x ∈ range d, f (x + n)) := by
    simpa only [add_comm] using h.symm.trans (by rw [Nat.add_comm d n]; exact h')
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith only [heq]

theorem strip_bound {f : ℕ → ℝ} (mono : Monotone f) (n d : ℕ) :
    ∑ j ∈ range n, (f (j+d) - f j) ≤ (d : ℝ) * (f (n+d) - f 0) := by
  rw [sum_increments]
  calc
    _ ≤ ∑ _i ∈ range d, (f (n+d) - f 0) := by
      apply sum_le_sum
      intro i hi
      have : i < d := mem_range.mp hi
      exact sub_le_sub (mono (by omega)) (mono (Nat.zero_le _))
    _ = _ := by simp [mul_sub]

/-- Finite form of the estimate from low-entropy blocks and the mutual
information of the distinguishing bit. The local test may be vacuous
on high-entropy blocks. -/
theorem information_gain (I h : ℕ → ℝ) (mono : Monotone I)
    {n d : ℕ} {B cost : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ cost)
    (nonneg : ∀ j < n, 0 ≤ h j)
    (test : ∀ j < n, h j ≤ B → cost ≤ I (j+d) - I j) :
    cost * ((n : ℝ) * B - ∑ j ∈ range n, h j) ≤
      B * (d : ℝ) * (I (n+d) - I 0) := by
  have one (j : ℕ) (hj : j < n) :
      cost * (B - h j) ≤ B * (I (j+d) - I j) := by
    by_cases low : h j ≤ B
    · calc
        _ ≤ cost * B := mul_le_mul_of_nonneg_left (sub_le_self _ (nonneg j hj)) hc
        _ = B * cost := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (test j hj low) hB
    · exact (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (le_of_not_ge low))).trans
        (mul_nonneg hB (sub_nonneg.mpr (mono (by omega))))
  have hsum := sum_le_sum (s := range n) fun j hj => one j (mem_range.mp hj)
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  exact hsum.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (strip_bound mono n d) hB)


/-- The entropy used in the k-level tests can overlap at most k times.
Here the tests start at shift j+a-k, with k ≤ a ≤ d. -/
theorem sum_entropy {H : ℕ → ℝ} (mono : Monotone H) (h0 : 0 ≤ H 0)
    {k a d : ℕ} (hka : k ≤ a) (had : a ≤ d) (n : ℕ) :
    ∑ j ∈ range n, (H (j+a) - H (j+a-k)) ≤ (k : ℝ) * H (n+d) := by
  let f := fun j : ℕ => H (j + (a-k))
  have fm : Monotone f := fun _ _ h => mono (Nat.add_le_add_right h _)
  have hr : ∀ j, H (j+a) - H (j+a-k) = f (j+k) - f j := by
    intro j
    dsimp [f]
    congr 2 <;> omega
  simp_rw [hr]
  refine (strip_bound fm n k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have le : f (n+k) ≤ H (n+d) := mono (show n+k+(a-k) ≤ n+d by omega)
  exact (sub_le_self _ (h0.trans (mono (show 0 ≤ 0+(a-k) by omega)))).trans le

/-- A common schedule for every target level feeds directly into the
information increment bound.  The hypothesis 'localTest' is the averaged
fine-minus-coarse information estimate with the denominator cleared. -/
theorem scheduled_gain (H I p : ℕ → ℝ) (J : Finset ℕ)
    {n k a d lo hi g : ℕ} {B β η rate : ℝ}
    (monoH : Monotone H) (h0 : 0 ≤ H 0) (monoI : Monotone I)
    (hka : k ≤ a) (had : a ≤ d)
    (hp : ∀ j, 0 ≤ p j) (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hr : 0 ≤ rate) (hB : 0 ≤ B)
    (levels : ∀ z ∈ J, z ≤ hi ∧ η ≤ p z)
    (enough : lo + n + a + g ≤ J.card)
    (span : lo ≤ hi)
    (rateBound : (↑(Icc lo hi).card : ℝ) * rate ≤ β * ((g : ℝ) * η))
    (localTest : ∀ j < n, H (j+a) - H (j+a-k) ≤ B →
      β * ∑ t ∈ Icc lo hi, p (t+(j+a)) ≤
        (↑(Icc lo hi).card : ℝ) * (I (j+d) - I j)) :
    rate * ((n : ℝ) * B - (k : ℝ) * H (n+d)) ≤
      B * (d : ℝ) * (I (n+d) - I 0) := by
  let h := fun j : ℕ => H (j+a) - H (j+a-k)
  have pos : 0 < (↑(Icc lo hi).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show (Icc lo hi).Nonempty from
      ⟨lo, mem_Icc.mpr ⟨le_rfl, span⟩⟩)
  have hn (j : ℕ) (_hj : j < n) : 0 ≤ h j := sub_nonneg.mpr (monoH (by omega))
  have gain (j : ℕ) (hj : j < n) (hsmall : h j ≤ B) : rate ≤ I (j+d) - I j := by
    have prof := schedule p hp J hη (i := j+a) (lo := lo) (g := g) levels (by omega)
    exact le_of_mul_le_mul_left (rateBound.trans
      ((mul_le_mul_of_nonneg_left prof hβ).trans (localTest j hj hsmall))) pos
  refine le_trans ?_ (information_gain I h monoI hB hr hn gain)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (sum_entropy monoH h0 hka had n) _) hr

end Information

section Exceptions

/-- Number of active integer indices in a half-open interval. -/
def visits (J : Set ℕ) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Ico a (a+b)).filter fun j => j ∈ J

@[simp] theorem mem_visits {J : Set ℕ} {a b i : ℕ} :
    i ∈ visits J a b ↔ (a ≤ i ∧ i < a+b) ∧ i ∈ J := by
  classical
  simp [visits]

/-- The cut-off may depend on the length of the interval. -/
def Sparse (J : Set ℕ) (C : ℕ) : Prop :=
  ∀ b : ℕ, ∃ A : ℕ, ∀ a ≥ A, (visits J a b).card ≤ C

/-- Separated scales in one residue class use the same entropy window.
The allowed starting threshold can depend on b. The step gain and the
available entropy per window are uniform in b and the residue. -/
theorem sparse_of_gains (J : Set ℕ) {r C : ℕ} {gain budget : ℝ}
    (hr : 0 < r) (hg : 0 < gain) (bound : budget ≤ C * gain)
    (rows : ∀ b : ℕ, ∃ A : ℕ, ∀ a ≥ A, ∀ u ∈ range r,
      let l := ((visits J a b).filter fun j => j % r = u).card
      ∃ M : ℝ, 0 < M ∧ ∃ E : ℕ → ℝ,
        E l - E 0 ≤ budget * M ∧
        ∀ j < l, gain * M ≤ E (j+1) - E j) :
    Sparse J (r*C) := by
  intro b
  obtain ⟨A,hA⟩ := rows b
  refine ⟨A, fun a ha => ?_⟩
  let F := fun u : ℕ => (visits J a b).filter fun j => j % r = u
  have cover : visits J a b ⊆ (range r).biUnion F := by
    intro j hj
    exact mem_biUnion.mpr ⟨j % r,mem_range.mpr (Nat.mod_lt _ hr),
      mem_filter.mpr ⟨hj,rfl⟩⟩
  have one (u : ℕ) (hu : u ∈ range r) : (F u).card ≤ C := by
    obtain ⟨M,hM,E,top,g⟩ := hA a ha u hu
    have sum : ((F u).card : ℝ) * (gain * M) ≤ E (F u).card - E 0 := by
      have hsum := sum_le_sum (s := range (F u).card) fun j hj => g j (mem_range.mp hj)
      rw [sum_const, card_range, nsmul_eq_mul, sum_range_sub E] at hsum
      exact hsum
    have total := sum.trans (top.trans (mul_le_mul_of_nonneg_right bound hM.le))
    rw [mul_assoc (C : ℝ)] at total
    exact_mod_cast (le_of_mul_le_mul_right total (mul_pos hg hM))
  calc
    _ ≤ ((range r).biUnion F).card := card_le_card cover
    _ ≤ ∑ u ∈ range r, (F u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ range r, C := sum_le_sum one
    _ = r * C := by simp


/-- A finite covering of every moving interval by a fixed initial piece
and disjoint blocks of length b, including the last partial block. -/
theorem interval_count {J : Set ℕ} {A b C : ℕ} (hb : 0 < b)
    (lim : ∀ s ≥ A, (visits J s b).card ≤ C) (a n : ℕ) :
    (visits J a n).card ≤ A + (n / b + 1) * C := by
  let s := max A a
  let F := fun u => visits J (s + u * b) b
  have cover : visits J a n ⊆ range A ∪ (range (n / b + 1)).biUnion F := by
    intro i hi
    obtain ⟨⟨hai,hin⟩,hJi⟩ := mem_visits.mp hi
    by_cases hlo : i < A
    · exact mem_union_left _ (mem_range.mpr hlo)
    have hsi : s ≤ i := max_le (by omega) hai
    have has : a ≤ s := le_max_right _ _
    have hdiv : (i - s)/b ≤ n/b := Nat.div_le_div_right (show i - s ≤ n by omega)
    have hrem := Nat.mod_lt (i - s) hb
    have he := Nat.mod_add_div (i - s) b
    rw [Nat.mul_comm b] at he
    refine mem_union_right _ (mem_biUnion.mpr
      ⟨(i-s)/b,mem_range.mpr (by omega),mem_visits.mpr ⟨?_,hJi⟩⟩)
    omega
  have small (u : ℕ) (_hu : u ∈ range (n / b + 1)) : (F u).card ≤ C :=
    lim _ ((le_max_left A a).trans (Nat.le_add_right _ _))
  have h := card_le_card cover
  refine (h.trans (card_union_le _ _)).trans ?_
  rw [card_range]
  apply Nat.add_le_add_left
  exact card_biUnion_le.trans ((sum_le_sum small).trans (by simp))

/-- Sparse indices have zero upper Banach density.  The threshold is
uniform in the starting point of the long interval. -/
theorem Sparse.density {J : Set ℕ} {C : ℕ} (h : Sparse J C)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a, ((visits J a n).card : ℝ) ≤ ε * n := by
  obtain ⟨b,hb⟩ := exists_nat_gt (2 * (C : ℝ) / ε)
  have hp : 0 < b := by
    have hw : (0 : ℝ) < b := lt_of_le_of_lt (by positivity) hb
    exact_mod_cast hw
  have hb' := (div_lt_iff₀ he).mp hb
  obtain ⟨A,hA⟩ := h b
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 * ((A : ℝ) + C)) / ε)
  refine ⟨N, fun n hn a => ?_⟩
  have ha := (div_lt_iff₀ he).mp
    (lt_of_lt_of_le hN (show (N : ℝ) ≤ n by exact_mod_cast hn))
  have hd : ((n / b : ℕ) : ℝ) * (b : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n b
  have count : ((visits J a n).card : ℝ) ≤
      (A : ℝ) + (((n / b : ℕ) : ℝ) + 1) * C := by
    exact_mod_cast interval_count hp hA a n
  have hpart := mul_le_mul_of_nonneg_left hb'.le
    (show (0 : ℝ) ≤ (↑(n / b : ℕ) : ℝ) by positivity)
  have hsize := mul_le_mul_of_nonneg_right hd he.le
  linarith only [count, ha, hpart, hsize]

/-- Uniform moving averages for the absolute covering deviation. -/
theorem moving_averages (f : ℕ → ℝ) {U : ℝ} (hu : 0 < U)
    (upper : ∀ i, f i ≤ U)
    (sparse : ∀ δ : ℝ, 0 < δ → ∃ C, Sparse {i | δ < f i} C)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a,
      (∑ i ∈ Ico a (a+n), f i) ≤ ε * n := by
  classical
  obtain ⟨C,hC⟩ := sparse (ε / 2) (by positivity)
  obtain ⟨N,hN⟩ := hC.density (ε := ε / 2 / U) (by positivity)
  refine ⟨N, fun n hn a => ?_⟩
  have count := hN n hn a
  rw [div_mul_eq_mul_div, le_div_iff₀ hu] at count
  have point (i : ℕ) :
      f i ≤ ε / 2 + if ε / 2 < f i then U else 0 := by
    split
    · linarith [upper i]
    · linarith
  calc
    _ ≤ ∑ i ∈ Ico a (a+n), (ε / 2 + if ε / 2 < f i then U else 0) :=
      sum_le_sum fun i _ => point i
    _ = (n : ℝ) * (ε / 2) + ((visits {i | ε / 2 < f i} a n).card : ℝ) * U := by
      rw [sum_add_distrib, ← sum_filter]
      simp [visits]
      left
      congr 1
    _ ≤ _ := by linarith

end Exceptions

end WindowProducts
