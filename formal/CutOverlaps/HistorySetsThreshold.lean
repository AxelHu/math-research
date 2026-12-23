import CutOverlaps.HistorySetsGibbs

/-! A single scalar threshold abstracts free selection at variable
lengths, as well as the fixed-length polynomial retention version. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

def Available (F : OpenFamily Ω f) (K : Set ℂ) (D s : ℝ) : Prop :=
  ∀ N : ℕ, ∀ B : ℝ, ∃ n ≥ N, ∃ E ⊆ level F n, Chosen E D ∧ B ≤ part E (scale K) s

theorem Retains.available (h : Retains F K D s) (c : Core F K)
    (hs : 0 ≤ s) (pos : 0 < pressure K F s) : Available F K D s := by
  obtain ⟨k,C,hC,all⟩ := h
  intro N B
  obtain ⟨n,⟨E,sub,good,keep⟩,ge,bound⟩ := (all.and ((eventually_ge_atTop N).and
    (c.retained_growth hs pos hC k B))).exists
  exact ⟨n,ge,E,sub,good,(bound E keep).le⟩

theorem Available.lower (h : Available F K D s) (c : Core F K) (shape : Shape Ω f D)
    (hs : 0 ≤ s) (cap : s ≤ D) : ENNReal.ofReal s ≤ dimH K := by
  obtain ⟨q⟩ := c.control
  obtain ⟨n,long,E,sub,good,large⟩ := h (q.N+1) (q.C^s)
  exact good.lower c shape q sub (by omega) (by omega) hs cap large

def Selects (F : OpenFamily Ω f) (K : Set ℂ) (D : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < D → 0 < pressure K F s → Available F K D s

theorem Selects.of_retains (c : Core F K)
    (all : ∀ s : ℝ, 0 < s → s < D → 0 < pressure K F s → Retains F K D s) :
    Selects F K D :=
  fun s hs cap pos => (all s hs cap pos).available c hs.le pos

end CutOverlaps.History.Sets
