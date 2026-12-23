import CutOverlaps.PlaceSelectRiserFinal
import CutOverlaps.PairOpenStatement

/-! Passing back to *all* original lengths. In particular the zero
below is the zero of the original distinct-map pressure, even when the
linearizing coordinate and the contraction only work on long blocks. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers

universe u

variable {A : Type u} [Fintype A] {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o : ℂ}
    {F : OpenFamily Ω f} {D : ℝ}

def Scalar (F : OpenFamily Ω f) (K : Set ℂ) (D : ℝ) : Prop :=
  ∃! s : ℝ, 0 ≤ s ∧ pressure K F s = 0 ∧ Result K (min D s)

theorem Core.scalar (c : Core F K) (shape : Shape Ω f D) :
    Scalar F K D := by
  obtain ⟨z,hz⟩ := F.conn.nonempty
  obtain ⟨i,_⟩ := F.moves z hz
  letI : Nonempty A := ⟨i⟩
  apply c.no_gap shape
  intro bad
  obtain ⟨n,_,U,g,G,L,I,V,w,r,p⟩ := c.normalization shape bad 1
  exact Riser.impossible p

theorem scalar_cases (F : OpenFamily Ω f) (ho : o ∈ Ω) :
    let K := attractor f o
    (¬ AllReal Ω f → Scalar F K 2) ∧
    (InvariantCurve Ω (range f) → Scalar F K 1) := by
  obtain ⟨i,_⟩ := F.moves o ho
  letI : Nonempty A := ⟨i⟩
  have c := core F ho
  exact ⟨fun nr => c.scalar (.inr ⟨rfl,nr⟩),fun h => c.scalar (.inl ⟨rfl,h⟩)⟩

/-- Cases I and II of the distinct-map formula, starting only with
the open-domain assumptions and the relevant geometric alternative. -/
theorem scalar_data
    (op : IsOpen Ω) (conn : IsConnected Ω)
    (hol : ∀ i, DifferentiableOn ℂ (f i) Ω) (inj : ∀ i, InjOn (f i) Ω)
    (compact : ∀ i, IsCompact (closure (f i '' Ω))) (sub : ∀ i, closure (f i '' Ω) ⊆ Ω)
    (moves : ¬ ∃ p ∈ Ω, ∀ i, f i p = p) (ho : o ∈ Ω) :
    let F := OpenFamily.of_data op conn hol inj compact sub moves
    let K := attractor f o
    IsCompact K ∧ K.Infinite ∧ K ⊆ Ω ∧ K = ⋃ i, f i '' K ∧
    (∀ m n, ∀ a ∈ level F m, ∀ b ∈ level F n, EqOn (act a) (act b) K ↔ a = b) ∧
    (∀ s : ℝ, 0 ≤ s →
      Tendsto (fun n : ℕ => DistinctPressure.Pressure.bits (Z K F s n) / n)
        atTop (𝓝 (pressure K F s))) ∧
    (∃! s : ℝ, 0 ≤ s ∧ pressure K F s = 0) ∧
    (¬ AllReal Ω f → Scalar F K 2) ∧
    (InvariantCurve Ω (range f) → Scalar F K 1) := by
  let F := OpenFamily.of_data op conn hol inj compact sub moves
  obtain ⟨i,_⟩ := F.moves o ho
  letI : Nonempty A := ⟨i⟩
  obtain ⟨closed,inf,inside,fix,_,equal,lim,root,_⟩ := domain F ho
  exact ⟨closed,inf,inside,fix,equal,lim,root,scalar_cases F ho⟩

end CutOverlaps.History.Sets
