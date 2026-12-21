import CutOverlaps.CanonicalSeries

noncomputable section

/-! Rotation entropy rate zero implies the same
statement for the markers, including all scales. The
bound on the joint table is uniform in the number
and lengths of its entries. -/

open Finset MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A}

theorem RatioMark.rate_le (p : Process A) (s : A → RatioMark K) :
    rateOf s p ≤ rateOf (RatioMark.linear s) p := by
  apply Similarity.comparison
  intro n x y h
  apply (product_eq _ _ _ _).mpr
  have labels := (product_eq _ _ _ _).mp h.1
  have counts := h.2
  rw [Similarity.counts_at] at counts
  change Similarity.tally n y = Similarity.tally n x at counts
  apply RatioMark.ext
  · rwa [RatioMark.act_word,RatioMark.act_word]
  rw [RatioMark.ratio_word,RatioMark.ratio_word,Similarity.scalars (fun a => (s a).ratio) n y,
    Similarity.scalars (fun a => (s a).ratio) n x,counts]

theorem RatioMark.rate_maps (p : Process A)
    {r : A → ℝ} {U : A → Module.End ℝ (Space K)}
    (pos : ∀ a, 0 < r a) (small : ∀ a, r a < 1) (iso : ∀ a x, ‖U a x‖ = ‖x‖)
    (zero : rateOf U p = 0) : rateOf (RatioMark.maps r U pos small iso) p ≤ 0 :=
  (RatioMark.rate_le p _).trans ((Similarity.rate_le p r U).trans_eq zero)

theorem RatioMark.cheap {s : A → RatioMark K} (zero : rateOf s p ≤ 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≥ n, entropyOf p (productLabel s i) ≤ ε*i := by
  have small := (rate_limit s p).eventually_lt_const (zero.trans_lt pos)
  obtain ⟨n,ok⟩ := eventually_atTop.1 (small.and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop n] with j hj i hi
  obtain ⟨e,g⟩ := ok i (hj.trans hi)
  exact ((div_lt_iff₀ (by exact_mod_cast g : 0 < (i:ℝ))).mp e).le

end CutOverlaps.Dictionary

/-! Exact stationary entropy of each marker, and a
subadditive bound on their joint information. -/

open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer Cells

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {N n m : ℕ} {S : Finset ℕ} (a : Layout N n m S)
    (s : A → RatioMark K) (c : A → Space K)

def factor (j : Fin m) (x : Samples (a.laws hp)) :=
  (a.frames s c).marks (a.laws hp) x j

theorem price_factor (j : Fin m) :
    price (a.joint hp) (a.factor hp s c j) = entropyOf p (productLabel s (a.len j)) := by
  refine Eq.trans ?_ (entropy_shift p (productLabel s (a.len j)) (a.pos j.val))
  apply price_read (a.source hp)
  intro x y
  rw [factor,factor,a.marked,a.marked]
  exact (product_eq s (a.len j) _ _).symm

theorem table {ε : ℝ} (budget : ∀ i ≥ n, entropyOf p (productLabel s i) ≤ ε*i) :
    price (a.joint hp) ((a.frames s c).marks (a.laws hp)) ≤ ε*N := by
  refine (Shared.sum (a.joint hp) (fun j => label (a.factor hp s c j)) univ (blank _)
    (label ((a.frames s c).marks (a.laws hp)))
    (fun _ _ h => funext fun j => h j (mem_univ j))).trans ?_
  refine (sum_le_sum (s := Finset.univ) (g := fun j => ε*(a.len j))
    (f := fun j => price (a.joint hp) (a.factor hp s c j))
    (fun j _ => (a.price_factor hp s c j).trans_le (budget _ (a.short j)))).trans ?_
  rw [←mul_sum,←Nat.cast_sum,a.total]

end CutOverlaps.Dictionary.Layout
