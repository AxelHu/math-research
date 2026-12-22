import CutOverlaps.PlaneGainStep

/-! The same projection must work on every old label and on every
possible coupled signal. All sets in this choice are finite. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells

variable {A B : Type*}

def pairDelta (Z : A → Bool → B → ℂ) (a : A) (b : B) := Z a false b - Z a true b

def vectorEntry (L : ℕ) (Z : A → Bool → B → ℂ) (s : A × Bool) (b : B) : ℤ × ℤ :=
  planeBin L (Z s.1 s.2 b)

theorem fitting [Finite A] [Finite B]
    (L n : ℕ) (Z : A → Bool → B → ℂ) :
    ∃ e : Code, Keeps (vectorEntry L Z) n e ∧
      ∀ s : Fin n → A × Bool, ∀ a, Fits e (difference (tower (vectorEntry L Z) s)) L (pairDelta Z a) := by
  let V := Fin n → A × Bool
  let H := Fin n → B
  let r := vectorEntry L Z
  let u (t : V × H) := tower r t.1 t.2
  let v (t : V × (H × H)) := difference (tower r t.1) t.2
  let w (t : V × A × ((H × H) × B)) :=
    difference (tower r t.1) t.2.2.1 + planeBin L (pairDelta Z t.2.1 t.2.2.2)
  obtain ⟨e,h⟩ := embed_set ((finite_range u).union ((finite_range v).union (finite_range w)))
  refine ⟨e,fun s => h.mono ?_,fun s a => ⟨h.mono ?_,h.mono ?_⟩⟩
  · rintro _ ⟨x,rfl⟩
    exact Or.inl ⟨(s,x),rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact Or.inr (Or.inl ⟨(s,x),rfl⟩)
  · rintro _ ⟨x,rfl⟩
    exact Or.inr (Or.inr ⟨(s,a,x),rfl⟩)

end CutOverlaps.PlaneGain
