import CutOverlaps.FirstReport
import CutOverlaps.ProductSpan
import CutOverlaps.ReportTotal

/-! Exact interface to the tree estimate. The input concerns
a spelling report at the stated accuracy and a separated report
on products, with no assumptions on returns or previous words. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A : Type*} {b n i s k j : ℕ} {x y : Path A}

theorem subword (len : j+n ≤ b) (same : block 0 b x = block 0 b y) :
    block j n x = block j n y := by
  funext u
  have lt : j+u.val < b := by omega
  simpa [block] using congrFun same ⟨_,lt⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem initial_read {B : ℕ → Type*} (q : Tower A n B) (hs : n ≤ s) :
    (words A (spanLength n s k)).refines (q.initial i s k) := by
  intro y x hx
  have same : block 0 (spanLength n s k) x = block 0 (spanLength n s k) y := hx
  constructor
  · refine Cells.mem_list.mpr fun j hj => ?_
    have stop : j*s+n ≤ spanLength n s k := by
      have b := Nat.mul_le_mul_right s (show j ≤ k-1 by omega)
      unfold spanLength
      omega
    have e (z : Path A) : block 0 n (shift ((j:ℤ)*s) z) = block (j*s) n z := by
      funext u
      simp [block,shift,add_comm]
    apply congrArg (q.label i)
    rw [e,e]
    exact subword stop same
  · refine Cells.mem_list.mpr fun j hj => ?_
    have stop : j*s+n+(s-n) ≤ spanLength n s k := by
      have b := Nat.mul_le_mul_right s hj
      rw [Nat.succ_mul] at b
      unfold spanLength
      omega
    exact subword stop same

structure Profile where
  C : ℝ
  cost : 0 ≤ C
  e : ℕ → ℝ
  decreasing : Antitone e
  nonneg : ∀ i, 0 ≤ e i
  decay : Tendsto e atTop (𝓝 0)

def Profile.price (u : Profile) (N : ℕ) :=
  u.C * (1 + (N:ℝ) * (u.e ((2:ℕ)^N / 8) - u.e (((2:ℕ)^N)^7)))

variable {M ι : Type*} [Monoid M] [MetricSpace M] [Nonempty A]
    {p : Process A} {ν : ι → Measure (Future A)} {ε η : ℝ}

def TreeAt (f : A → M) (d : Ends p ν ε η) (u : Profile) (N : ℕ) : Prop :=
  ∀ b ≤ N, ∀ F Z : Cells (Path A), (words A b).refines F →
    (productLabel f b).refines Z →
    Accurate f b F (tolerance (magnitude N / 2)) →
    Apart f b Z (tolerance (magnitude N ^ 4)) →
    ∃ j, Cells.entropy (ProbabilityTheory.cond p.law (d.rejected j b N)ᶜ) univ Z F ≤ u.price N

def TreeReports (f : A → M) (d : Ends p ν ε η) : Prop :=
  ∃ u, ∀ᶠ N in atTop, TreeAt f d u N

variable {d : Ends p ν ε η} {u : Profile} {c : ℕ} {f : A → M}

theorem TreeAt.concrete (tree : TreeAt f d u (width c n i)) (ok : Compatible M)
    (hc : 0 < c) (hm : Fintype.card A ≤ n) (big : 2 ≤ n)
    (hs : n ≤ s) (hs' : s ≤ c*n) :
    ∃ j, Cells.entropy (ProbabilityTheory.cond p.law
      (d.rejected j (spanLength n s (2^i)) (width c n i))ᶜ)
        univ (Z f c n s i) ((Q f c n).initial i s (2^i)) ≤ treeBound u.C u.e c n i := by
  exact tree _ (schedule_length hs hs' i) _ _ (initial_read _ hs)
    (resolves _ _ (tolerance_pos _).le)
    (fun _ _ h => F₀_accuracy ok hs hc (by omega) h)
    (fun _ _ h => (apart_Z hc hm big hs hs' h).le)

end CutOverlaps.Components
