import CutOverlaps.HistoryComplexEntry

/-! An affine coordinate on an invariant neighborhood extends to an
affine coordinate on the entire original domain. Precomposition by a
single trapping word preserves the affine identities on the smaller
set, and the identity theorem extends them to the whole domain. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Function

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

def LinearIn (H F : ℂ → ℂ) (Ω : Set ℂ) :=
  ∃ a b : ℂ, ∀ z ∈ Ω, H (F z) = a * H z + b

theorem LinearIn.comp {G : ℂ → ℂ} (h : LinearIn H F Ω) (g : LinearIn H G Ω)
    (maps : MapsTo G Ω Ω) : LinearIn H (F ∘ G) Ω := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,g⟩ := g
  refine ⟨a*c,a*d+b,?_⟩
  intro z hz
  rw [comp_apply,h _ (maps hz),g _ hz]
  ring

theorem LinearIn.iterated (h : LinearIn H F Ω) (maps : MapsTo F Ω Ω) (n : ℕ) :
    LinearIn H (F^[n]) Ω := by
  induction n with
  | zero => exact ⟨1,0,fun z _ => by simp⟩
  | succ n ih => rw [iterate_succ]; exact ih.comp h maps

theorem linear_word (h : ∀ i, LinearIn H (φ i) Ω)
    (maps : ∀ i, MapsTo (φ i) Ω Ω) (w : List A) : LinearIn H (AnalyticOverlaps.Field.word φ w) Ω := by
  induction w with
  | nil => exact ⟨1,0,fun z _ => by simp [AnalyticOverlaps.Field.word]⟩
  | cons i w ih => exact ih.comp (h i) (maps i)

theorem affine_extension (conn : IsPreconnected Δ) (letters : ∀ i, Regular Δ (φ i))
    (inj : ∀ i, InjOn (φ i) Δ)
    (op : IsOpen Ω) (sub : Ω ⊆ Δ) (live : Ω.Nonempty)
    (maps : ∀ i, MapsTo (φ i) Ω Ω)
    (capture : ∃ n : ℕ, MapsTo ((AnalyticOverlaps.Field.word φ w)^[n]) Δ Ω)
    (h : AffineIn Ω φ) : AffineIn Δ φ := by
  obtain ⟨H,hol,injective,eq⟩ := h
  obtain ⟨n,hn⟩ := capture
  let G := H ∘ (AnalyticOverlaps.Field.word φ w)^[n]
  have analytic : AnalyticOnNhd ℂ G Δ := hol.comp ((Regular.words letters w).iterates n).analytic hn
  have one : InjOn ((AnalyticOverlaps.Field.word φ w)^[n]) Δ :=
    (word_injective letters inj w).iterate (Regular.words letters w).maps n
  refine ⟨G,analytic,injective.comp one hn,?_⟩
  obtain ⟨x,hx⟩ := live
  obtain ⟨a,b,rule⟩ := (linear_word eq maps w).iterated (word_maps maps w) n
  intro j
  obtain ⟨c,d,letter⟩ := eq j
  refine ⟨c,a*d+b-c*b,?_⟩
  have rhs : AnalyticOnNhd ℂ (fun z => c * G z + (a*d+b-c*b)) Δ :=
    (analyticOnNhd_const.mul analytic).add analyticOnNhd_const
  apply (analytic.comp (letters j).analytic (letters j).maps).eqOn_of_preconnected_of_eventuallyEq
    rhs conn (sub hx)
  filter_upwards [op.mem_nhds hx] with z hz
  simp only [G,comp_apply,rule _ (maps j hz),rule _ hz,letter z hz]
  ring

end CutOverlaps.History
