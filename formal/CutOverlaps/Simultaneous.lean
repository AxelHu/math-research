import CutOverlaps.Safe
import CutOverlaps.Visible

/-!
# Uniform estimates for all lengths and all section tests

Only the size of the exceptional set depends on the observed process.
The exponential rate is determined by the row floor and the section test.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps

variable {Ω α β : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω}
    {X : Ω → α} {V : Ω → β} {f : Ω → ℝ} {T : Ω → Ω}
    [Fintype α] [DecidableEq α] [Fintype β]

def window (T : Ω → Ω) (X : Ω → α) (n : ℕ) (x : Ω) (i : Fin n) := X (T^[i.val] x)

def AllTests (μ : Measure Ω) (T : Ω → Ω) (X : Ω → α) (V : Ω → β)
    (G : Set Ω) (q : α → ℝ) (r c : ℝ) : Prop :=
  ∀ (n : ℕ) (E : (Fin n → β) → Finset (Fin n → α))
    (marked : (Fin n → β) → Finset (Fin n)),
    (∀ v, Tested (E v) (marked v) q r) →
    (∀ v, 3*n ≤ 4*(marked v).card) →
    μ.real ({x | window T X n x ∈ E (window T V n x)} ∩ G) ≤ Real.exp (-(n*c))

theorem simultaneous (hT : MeasurePreserving T μ μ)
    (h : Record m (fun i => X ∘ T^[i]) (fun i => f ∘ T^[i]) m₀)
    (hv : ∀ (i : ℕ) v, MeasurableSet[m 0] {x | V (T^[i] x) = v})
    (hi : Integrable f μ)
    {p : β → α → ℝ} (hn : ∀ v a, 0 ≤ p v a) (hs : ∀ v, ∑ a, p v a = 1)
    (hp : ∀ i a, ∀ᵐ x ∂μ,
      μ[({z | X (T^[i] z) = a} : Set Ω).indicator (fun _ => (1:ℝ)) | m i] x ≤
        Real.exp (f (T^[i] x)) * p (V (T^[i] x)) a)
    {q : α → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1)
    {c r δ : ℝ} (hc : 0 < c) (hd : 0 ≤ δ)
    (ht : 0 ≤ 1-δ+δ*r) (hu : 1-δ+δ*r ≤ Real.exp (-(4*c)))
    {B : Set Ω} (mb : MeasurableSet B) (floor : ∀ x ∉ B, ∀ a, δ*q a ≤ p (V x) a) :
    ∃ G : Set Ω, MeasurableSet G ∧
      μ.real Gᶜ ≤ (∫ x, f x ∂μ) / c + 4*μ.real B ∧ AllTests μ T X V G q r c := by
  have mf : Measurable f := (h.seen 0).mono (h.full 0) le_rfl
  have nf : ∀ x, 0 ≤ f x := h.nn 0
  refine ⟨safe T f B c, (within_measurable hT.measurable mf c).inter
    (within_measurable hT.measurable (bit_measurable mb) (1/4)),
    safe_tail hT mf hi nf mb hc,?_⟩
  intro n E marked test many
  let P (v : Fin n → β) (i : ℕ) := if hi' : i < n then p (v ⟨i,hi'⟩) else q
  have mv (v : Fin n → β) : MeasurableSet[m 0] {x | window T V n x = v} := by
    simp only [funext_iff,Set.setOf_forall]
    exact MeasurableSet.iInter (fun i => hv i.val (v i))
  have np (v : Fin n → β) (i : ℕ) (a : α) : 0 ≤ P v i a := by
    unfold P
    split
    · exact hn _ _
    · exact hq _
  refine h.visible mv np ?_ ?_ hq h1 hc.le hd ht hu test many ?_ (fun x gx => gx.1 n)
  · intro v i
    simp [P,i.isLt,hs]
  · intro i il a
    simpa only [P,dif_pos il,Function.comp_apply,window] using hp i a
  · intro x gx
    obtain ⟨s,k,good⟩ := within_sites gx.2 n
    refine ⟨s,k,?_⟩
    intro i ii a
    simp only [P,dif_pos i.isLt]
    exact floor _ (good i ii) a

end CutOverlaps
