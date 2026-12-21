import CutOverlaps.FirstRetained
import CutOverlaps.OrdinaryReports
import CutOverlaps.FirstRemoval
import CutOverlaps.FirstLimit

/-! The continuation bound and test success are fixed before
choosing the coefficient of the ordinary exponential accuracy.
The tests are needed only on one canonical partition at each
word length. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.First
open Cells Components Grid Phase

universe uX

variable {A ι I X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [MetricSpace X] [CompactSpace X] {f : A → Action X}
    {p : Process A} {ν : ι → Measure (Future A)} [∀ j, IsProbabilityMeasure (ν j)]
    {ε η θ S : ℝ} {D : ℕ} {e : Ends p ν ε η}
    {V : ℕ → Cells (Path A)} {s : Presentation f I}

def Reports (s : Presentation f I) (θ : ℝ) (e : Ends p ν ε η)
    (V : ℕ → Cells (Path A)) : Prop :=
  ∃ C β : ℝ, 0 < β ∧ ∀ B₀ : ℕ, ∃ B ≥ B₀, ∀ᶠ n in atTop,
    Nonempty (Trial.{uX,_,_,_,_} s θ e n (ordinary f B n) (V n) C β)

theorem Reports.estimate (r : Reports.{uX,_,_,_,_} s θ e V)
    (product : ∀ n, (productLabel f n).refines (V n))
    (d : s.coding.Distortion D) (good : s.coding.Good p.law θ)
    (reports : OrdinaryReports f p S) :
    Estimate (fun n => entropyOf p (V n)) (Fintype.card A) S η := by
  obtain ⟨C,β,pos,tests⟩ := r
  let K := max C (2*(Fintype.card I:ℝ))
  obtain ⟨B₀,uniformity⟩ := uniform D K
  obtain ⟨B,base,trials⟩ := tests B₀
  obtain ⟨err,lim,coarse⟩ := reports.canonical B
  let u := (s.coding.scales θ).profile p 0 le_rfl
  refine ⟨expense K β e.D (count I),err,u.e,lim,u.decay,?_⟩
  filter_upwards [uniformity B base,trials,coarse,large_scale pos] with n levels t price size
  obtain ⟨t⟩ := t
  obtain ⟨a,fits⟩ := levels t.q t.high
  obtain ⟨j,bound⟩ := t.retained a fits d good (ordinary_accurate _ _ _)
    (le_max_left _ _) (le_max_right _ _) size (ordinary_spelled _ _ _) (product n)
  have word : (words A n).refines (productLabel f n) :=
    fun _ _ h => (product_eq _ _ _ _).mpr (multiply_depends _ _ h)
  exact (remove e j (word.trans (product n)) (ordinary f B n)).trans
    (add_le_add (add_le_add (add_le_add price le_rfl) bound) le_rfl)

theorem from_tests (hν : FamilyAC (base p) ν) (hε : 0 < ε)
    (product : ∀ n, (productLabel f n).refines (V n))
    (d : s.coding.Distortion D) (good : s.coding.Good p.law θ)
    (reports : OrdinaryReports f p S)
    (tests : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ e : Ends p ν ε η, Reports s θ e V) :
    Tendsto (excess (fun n => entropyOf p (V n)) S) atTop (𝓝 0) := by
  apply vanishing (m := Fintype.card A)
  filter_upwards [tests,self_mem_nhdsWithin] with η h hη
  obtain ⟨e⟩ := two_ends hν hε hη
  exact (h e).estimate product d good reports

end CutOverlaps.First
