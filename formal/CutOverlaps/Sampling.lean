import CutOverlaps.Products
import CutOverlaps.OutsideRate
import CutOverlaps.SharedRate

/-! Inputs to the comparison argument, with the order of choices
explicit. At a fixed accuracy the sampling parameters, common set,
profile, endpoint tests and constants are fixed before the target
length is allowed to grow. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A]

structure Sampling (p : Process A) (η : ℝ) where
  h : ℕ
  K : ℕ
  c : ℕ
  positive : 0 < h
  guard : 8 ≤ K
  scale : K+1 ≤ c
  symbol : Type*
  visible : Type*
  [finite : Fintype symbol]
  [decide : DecidableEq symbol]
  X : Path A → symbol
  V : Path A → visible
  weights : symbol → ℝ
  r : ℝ
  exponent : ℝ
  rate : 0 ≤ exponent
  strong : rateEnough (Fintype.card A) h K exponent
  G : Set (Path A)
  measurable : MeasurableSet G
  small : p.law.real Gᶜ ≤ Real.sqrt η
  tests : AllTests p.law (shift h) X V G weights r exponent
  index : Type*
  ν : index → Measure (Future A)
  margin : ℝ
  ends : Ends p ν margin η
  C : ℝ
  cost : 0 ≤ C
  profile : ℕ → ℝ
  decreasing : Antitone profile
  nonneg : ∀ j, 0 ≤ profile j
  decay : Tendsto profile atTop (𝓝 0)
  err : ℕ → ℝ
  negligible : Tendsto err atTop (𝓝 0)

attribute [instance] Sampling.finite Sampling.decide

variable {p : Process A} {η : ℝ} {M : Type*} [Monoid M]

structure Stage (f : A → M) (S : ℝ) (d : Sampling p η) (a : ℕ) where
  labels : ℕ → Type*
  q : Tower A (a*d.h) labels
  m : ℕ
  Z : ℕ → Cells (Path A)
  j : ℕ → d.index
  terminal : q.reading m = productLabel f (a*d.h)
  resolves : ∀ i, (productLabel f (a*d.h)).refines (q.reading (i+1))
  comparison : ∀ i ∈ q.active m, ∀ l < (2:ℕ)^i,
    Nonempty (d.ends.returnData q (productLabel f (a*d.h)) Z a d.h d.K d.c j i l
      d.weights d.r d.X d.V)
  tree : ∀ i ∈ q.active m, Cells.entropy
    (ProbabilityTheory.cond p.law (d.ends.keep (a*d.h) ((d.K+1)*(a*d.h)) (fun u => 2^u)
      (width d.c (a*d.h)) j i))
    univ (Z i) (q.initial i ((d.K+1)*(a*d.h)) (2^i)) ≤
      treeBound d.C d.profile d.c (a*d.h) i
  coarse : entropyOf p (q.reading 0) ≤ (S+d.err a) * ((a*d.h:ℕ):ℝ)

namespace Stage

variable {f : A → M} {S : ℝ} {d : Sampling p η} {a : ℕ} (u : Stage f S d a)

theorem outside_bound (hp : p.Positive) (hη : 0 < η) (ha : 0 < a) :
    Cells.outside p (a*d.h) (productLabel f (a*d.h)) (u.q.reading 0) ≤
      remoteBound d.C d.profile d.c (a*d.h) +
        allowance (Fintype.card A) (a*d.h) (Real.sqrt η) (p.law.real d.Gᶜ) :=
  d.ends.tested_charge hp hη (Nat.mul_pos ha d.positive) u.q _ u.Z u.m u.terminal
    u.resolves rfl d.guard d.scale d.measurable u.j d.rate d.strong d.tests
    u.comparison d.cost d.decreasing d.nonneg u.tree

include u in
theorem entropy_bound (hp : p.Positive) (hη : 0 < η) (ha : 0 < a) :
    entropyOf p (productLabel f (a*d.h)) / ((a*d.h:ℕ):ℝ) ≤
      S + (d.err a + exteriorInfo p (a*d.h)/((a*d.h:ℕ):ℝ)) +
        (remoteBound d.C d.profile d.c (a*d.h) +
          allowance (Fintype.card A) (a*d.h) (Real.sqrt η) (p.law.real d.Gᶜ)) /
            ((a*d.h:ℕ):ℝ) := by
  have prod : (words A (a*d.h)).refines (productLabel f (a*d.h)) := by
    rw [←u.terminal]
    exact u.q.word_refines u.m
  have h := remove_exterior p prod (u.q.word_refines 0)
  have b := u.outside_bound hp hη ha
  have v : 0 < ((a*d.h:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos ha d.positive
  apply (div_le_iff₀ v).mpr
  rw [add_mul,add_mul,add_mul,div_mul_cancel₀ _ v.ne',div_mul_cancel₀ _ v.ne']
  linarith only [h,b,u.coarse]

end Stage
end CutOverlaps
