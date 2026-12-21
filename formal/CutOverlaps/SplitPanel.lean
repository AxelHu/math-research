import CutOverlaps.SplitTail

/-! One profile per label, fixed before any law,
auxiliary data or exceptional mask is chosen. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary
open Split

structure Panel {E D I : Type*} [AddCommMonoid E] [Fintype I]
    (g : Gauge E) (v : D → I → E) (n : ℕ) (ε C : ℝ) where
  mask : D → Mask n
  bound : ∀ t p, g.valid p → Fits (v t) p → ∀ A : Finset ℤ,
    p.information ≤ ε*n + C*(g.tail p A + ∑ h ∈ A, (mask t).weight h)

variable {E D I : Type*} [AddCommMonoid E] [Fintype I] {g : Gauge E}
    {v : D → I → E} {n : ℕ} {ε C B : ℝ}

theorem Scale.panel (s : Scale g B ε) (v : D → I → E)
    (size : (Fintype.card I:ℝ) ≤ B*n) (enough : g.C s.m ≤ ε*s.m*n/4) :
    Nonempty (Panel g v n ε s.factor) := by
  choose b h using fun t => s.uniform (v t) size enough
  exact ⟨⟨b,h⟩⟩

def Supported (v : D → I → E) (p : Law E) (σ : Fin p.size → D) :=
  ∀ i, ∃ S : Finset I, p.value i = ∑ j ∈ S, v (σ i) j

omit [Fintype I] in
theorem Supported.fiber {p : Law E} {σ : Fin p.size → D}
    (h : Supported v p σ) (t : Tags σ) :
    Fits (v t.val) (child p σ t) := by
  intro j
  have a := h (atIndex σ t j)
  rw [at_value σ t j] at a
  exact a

end CutOverlaps.Dictionary
