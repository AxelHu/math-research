import ChainOptima.TraceGap
import ChainOptima.FirstVariation

/-! Uniform truncation of the atom weights in a finite real span.
The diffuse part of each measure is arbitrary. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample
open scoped Classical

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

def atoms (μ : Measure α) := {x | 0 < atom μ x}

theorem controlled_measure (P : Set (Finset α)) (μ : Measure α) [IsFiniteMeasure μ] :
    Controlled P (atom μ) := by
  apply Controlled.of_total (C := μ.real Set.univ)
  intro T
  simp only [abs_of_nonneg (atom_nonneg μ _)]
  unfold atom
  rw [sum_measureReal_singleton]
  exact measureReal_mono (μ := μ) (Set.subset_univ _)

variable [PartialOrder α] {L : ℝ}

theorem capture_single (μ : Measure α) [IsFiniteMeasure μ] (h : ChainFiniteOn (atoms μ))
    (hL : 1 ≤ L) : ∃ F, Captures F L (atom μ) := by
  obtain ⟨F,hF⟩ := h.capture (W := fun _ : Unit => atom μ) Finset.univ
    (fun _ => controlled_measure _ μ) hL
  have hh := hF (fun _ => 1)
  have he : spanValue Finset.univ (fun _ : Unit => atom μ) (fun _ => 1) = atom μ := by
    funext x
    simp [spanValue]
  rw [he] at hh
  exact ⟨F,hh (atom_nonneg μ) (fun _ hx => hx)⟩

variable [Fintype ι]

def InAtomSpan (μ : ι → Measure α) (ν : Measure α) : Prop :=
  ∃ a : ι → ℝ, ∀ x, atom ν x = ∑ i, a i * atom (μ i) x

theorem capture_span (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    (h : ∀ i, ChainFiniteOn (atoms (μ i))) (hL : 1 ≤ L) :
    ∃ F : Finset α, ∀ ν : Measure α, InAtomSpan μ ν → Captures F L (atom ν) := by
  let A := ⋃ i, atoms (μ i)
  have ha : ChainFiniteOn A := ChainFiniteOn.iUnion h
  obtain ⟨F,hF⟩ := ha.capture (W := fun i => atom (μ i)) Finset.univ
    (fun i => controlled_measure _ (μ i)) hL
  refine ⟨F,?_⟩
  rintro ν ⟨a,he⟩
  have hh : atom ν = spanValue Finset.univ (fun i => atom (μ i)) a := funext he
  rw [hh]
  apply hF a
  · rw [← hh]
    exact atom_nonneg ν
  intro x hx
  by_contra hn
  have hz (i) : atom (μ i) x = 0 := le_antisymm
    (le_of_not_gt (fun h' => hn (Set.mem_iUnion.mpr ⟨i,h'⟩))) (atom_nonneg _ _)
  simp [spanValue,hz] at hx

end ChainOptima
