import CutOverlaps.RawPlan
import CutOverlaps.RateConclusion
import CutOverlaps.Selection

/-! Remaining geometric inputs, stated without a test set, an
exceptional-set estimate, an information rate or a choice of
sampling exponent. The side radius n and guard ratio K can each
be restricted to a cofinal set. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Slots

variable {A M ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Monoid M] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} {ℓ : ℕ}

structure Input (f : A → M) (S : ℝ) (e : Ends p ν ε η) (w : Word A ℓ → ℝ)
    (r : ℝ) (n K : ℕ) (u : Scales K) (a : ℕ) where
  labels : ℕ → Type*
  q : Tower A (a*rawLength ℓ n) labels
  m : ℕ
  Z : ℕ → Cells (Path A)
  j : ℕ → ι
  terminal : q.reading m = productLabel f (a*rawLength ℓ n)
  resolves : ∀ i, (productLabel f (a*rawLength ℓ n)).refines (q.reading (i+1))
  comparison : ∀ i ∈ q.active m, ∀ l < (2:ℕ)^i,
    Nonempty (e.returnData q (productLabel f (a*rawLength ℓ n)) Z a
      (rawLength ℓ n) K u.c j i l w r (chosen ℓ n) (surroundings ℓ n))
  tree : ∀ i ∈ q.active m, Cells.entropy
    (ProbabilityTheory.cond p.law
      (e.keep (a*rawLength ℓ n) ((K+1)*(a*rawLength ℓ n)) (fun t => 2^t)
        (width u.c (a*rawLength ℓ n)) j i))
    univ (Z i) (q.initial i ((K+1)*(a*rawLength ℓ n)) (2^i)) ≤
      treeBound u.C u.profile u.c (a*rawLength ℓ n) i
  coarse : entropyOf p (q.reading 0) ≤ (S+u.err a) * ((a*rawLength ℓ n:ℕ):ℝ)

variable {f : A → M} {S r : ℝ} {e : Ends p ν ε η} {w : Word A ℓ → ℝ}
    {a n K : ℕ} {u : Scales K}

def Input.stage (z : Input f S e w r n K u a) (hℓ : 0 < ℓ) (d : Draw p w r η n K) :
    Stage f S (d.sampling hℓ e u) a :=
  ⟨z.labels,z.q,z.m,z.Z,z.j,z.terminal,z.resolves,z.comparison,z.tree,z.coarse⟩

universe uLabels

def Comparisons (f : A → M) (S : ℝ) (e : Ends p ν ε η) (w : Word A ℓ → ℝ)
    (r : ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ᶠ K in atTop, ∃ u : Scales K,
    ∀ᶠ a in atTop, Nonempty (Input.{_,_,_,uLabels} f S e w r n K u a)

theorem from_process (hp : p.Positive) (hℓ : 0 < ℓ)
    (pos : ∀ a, 0 < w a) (ws : ∑ a, w a = 1) (nr : 0 ≤ r) (sr : r < 1)
    [∀ j, IsProbabilityMeasure (ν j)] (uniform : FamilyAC (base p) ν) (hε : 0 < ε)
    (geometry : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p ν ε η, Comparisons f S d w r) :
    rateOf f p ≤ S := by
  apply rate_le _ _ hp
  filter_upwards [geometry,self_mem_nhdsWithin] with η g hη
  obtain ⟨d⟩ := two_ends uniform hε hη
  obtain ⟨n,large,chooseK⟩ := ((g d).and_eventually (draw p hp pos ws nr sr hη)).exists
  obtain ⟨K,⟨u,stages⟩,⟨hd⟩⟩ := (large.and_eventually chooseK).exists
  refine ⟨hd.sampling hℓ d u,?_⟩
  filter_upwards [stages] with a ha
  exact ha.map (fun z => z.stage hℓ hd)

theorem from_selection (hp : p.Positive) (hℓ : 0 < ℓ)
    (pos : ∀ a, 0 < w a) (ws : ∑ a, w a = 1) (nr : 0 ≤ r) (sr : r < 1)
    (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (b j) k).real (R j)) (hε : 0 < ε)
    (geometry : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∀ d : Ends p (selected p b k R) ε η, Comparisons f S d w r) :
    rateOf f p ≤ S := by
  letI := selected_probability p b k R hδ mass
  exact from_process hp hℓ pos ws nr sr (selected_ac p b k R hδ hm mass) hε geometry

end CutOverlaps.Slots
