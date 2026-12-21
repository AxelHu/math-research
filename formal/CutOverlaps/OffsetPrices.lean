import CutOverlaps.TranslationEntropy

noncomputable section

/-! A single threshold for the block length covers
every offset and every positive number of tests. -/

open MeasureTheory MobiusOverlaps.Cuts Finset Filter
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Lags Layout Information

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} {s : A → RatioMark K} {c : A → Space K}

def actualRate (p : Process A) (s : A → RatioMark K) (c : A → Space K) :=
  rateOf (Affine.letter (RatioMark.linear s) c) p

structure Accurate (hp : p.Positive) (s : A → RatioMark K) (c : A → Space K)
    (ε : ℝ) (n : ℕ) : Prop where
  source : ∀ {N m : ℕ} {S : Finset ℕ} (a : Layout N n m S),
    n ≤ N → Frames.separate (a.laws hp) ≤ (sourceRate p+1)*N ∧
      Frames.separate (a.laws hp) - price (a.joint hp) id ≤ ε*N
  labels : ∀ i ≥ n, entropyOf p (productLabel s i) ≤ ε*i
  profit : (actualRate p s c - ε)*n ≤
    entropyOf p (productLabel (Affine.letter (RatioMark.linear s) c) n) -
      entropyOf p (productLabel s n)

theorem accurate (hp : p.Positive) (zero : rateOf s p ≤ 0)
    (c : A → Space K) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Accurate hp s c ε n := by
  have e := (rate_limit (Affine.letter (RatioMark.linear s) c) p).sub (rate_limit s p)
  have lt : actualRate p s c - ε < actualRate p s c - rateOf s p :=
    sub_lt_sub_left (zero.trans_lt pos) _
  filter_upwards [Layout.uniform hp pos,RatioMark.cheap zero pos,e.eventually_const_lt lt,
    eventually_gt_atTop 0] with n source labels profit pn
  rw [←sub_div] at profit
  exact ⟨source,labels,((lt_div_iff₀ (by exact_mod_cast pn : 0 < (n:ℝ))).mp profit).le⟩

theorem Accurate.relative {hp : p.Positive} {ε : ℝ} {n N m : ℕ} {S : Finset ℕ}
    (h : Accurate hp s c ε n) (a : Layout N n m S) {j : Fin m} (len : a.len j = n) :
    (actualRate p s c - ε)*n ≤ price (a.joint hp) ((a.view s c).value (a.laws hp) j) := by
  refine le_trans ?_ (a.price_relative hp s c j)
  rw [len]
  exact h.profit

end CutOverlaps.Dictionary

/-! The deterministic horizon, separate entropy,
total dependence, ordered marker entropy and exact
translation entropy are all controlled automatically. -/

open MeasureTheory MobiusOverlaps.Cuts Finset
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Lags Layout Information Series

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} {s : A → RatioMark K} {c : A → Space K}
    {hp : p.Positive} {r : ClockRange s} {t b m d : ℕ} {ε : ℝ}

def capacity (p : Process A) (r : ClockRange s) :=
  max (8*r.hi+1) (8*(sourceRate p+1))

theorem full_length (_pn : 0 < t*b) (pm : 0 < m) : t*b ≤ 8*(t*b)*m :=
  le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)) (Nat.le_mul_of_pos_right _ pm)

theorem volume_one (pn : 0 < t*b) (pm : 0 < m) : 1 ≤ volume t b m := by
  unfold Series.volume
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ m from pm)) (by exact_mod_cast (show 1 ≤ t*b from pn))

omit [Nonempty A] in
theorem cap (p : Process A) (r : ClockRange s) (pn : 0 < t*b) (pm : 0 < m) :
    (r.horizon (8*(t*b)*m):ℝ) ≤ capacity p r * volume t b m := by
  refine (r.upper_bound _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (volume_one pn pm))))
  rw [Series.total]
  linarith only [volume_one pn pm]

theorem Accurate.costs (h : Accurate hp s c ε (t*b)) (norm : normalized s c)
    (pn : 0 < t*b) (pm : 0 < m) (hd : r.long (8*(t*b)*m) d) (sep : gap s c (t*b) d) :
    let a := canonical hp r norm pn pm hd sep
    a.separate ≤ capacity p r*volume t b m ∧
    a.excess ≤ (8*ε)*volume t b m ∧
    a.multipliers ≤ (8*ε)*volume t b m ∧
    (actualRate p s c-ε)*volume t b m ≤ a.translations := by
  have full := full_length pn pm
  have src (u : Draws.Space (t*b) m) := h.source (Divide.layout u pm) full
  refine ⟨Average.le (fun u => ?_), Average.le (fun u => ?_), Average.le (fun u => ?_),
    Series.earned _ ?_⟩
  · refine (src u).1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (zero_le_one.trans (volume_one pn pm))))
    rw [Series.total]
    exact le_of_eq (by ring)
  · refine (src u).2.trans_eq ?_
    rw [Series.total]
    ring
  · refine ((Divide.layout u pm).table hp s c h.labels).trans_eq ?_
    rw [Series.total]
    ring
  intro u i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h.relative (Divide.layout u pm) ((Divide.layout u pm).tested j hj)

end CutOverlaps.Dictionary
