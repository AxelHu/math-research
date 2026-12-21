import TrigonometricGaps.Pairs

/-!
Every ordered subset of the given frequencies can be tested. Besides
the opposite sums and the coefficient signs, equality requires all
the extra frequencies to lie in the specified residue classes.
-/

noncomputable section
open Set MeasureTheory
open TrigonometricGaps.SymmetricGrid

namespace TrigonometricGaps.Pairs

variable {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ}

private theorem restrict_zeros (hfg : range f ⊆ range g)
    {μ : Measure ℝ} (hz : ∀ j, Dual.fourier μ (g j) = 0) (i : ι) :
    Dual.fourier μ (f i) = 0 := by
  obtain ⟨j,h⟩ := hfg (mem_range_self i)
  rw [← h, hz]

theorem mono [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j) (hfg : range f ⊆ range g) :
    Dual.M f ≤ Dual.M g := by
  have h := (Dual.M_pos hg).le
  obtain ⟨μ,hμ,hs,hz⟩ := (Dual.supportsDual_iff_M_le hg 0 h).mpr le_rfl
  exact (Dual.supportsDual_iff_M_le hf 0 h).mp ⟨μ,hμ,hs,restrict_zeros hfg hz⟩

variable {m : ℕ} [NeZero m] {a : Fin m → ℝ} {L : ℝ}
  [Fintype ι] [Nonempty ι]

theorem selection (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hle : ∀ i, a i + a i.rev ≤ L)
    (hf : ∀ j, 0 < f j) (hsub : range a ⊆ range f) :
    (m : ℝ)/L ≤ Dual.M f ∧
    (Dual.M f = (m : ℝ)/L ↔
      (∀ i, a i + a i.rev = L) ∧ Good L a ∧
      ∀ j, ∃ i, ∃ k : ℤ, f j = a i + k * L) := by
  obtain ⟨hl,he⟩ := estimate ha hp hle
  have hm := mono hp hf hsub
  have hl' := hl.trans hm
  refine ⟨hl', ?_, ?_⟩
  · intro heq
    obtain ⟨hs,hg⟩ := he.mp (le_antisymm (hm.trans_eq heq) hl)
    have hv : 0 ≤ (m : ℝ)/L := heq ▸ (Dual.M_pos hf).le
    obtain ⟨μ,hμ,hsup,hz⟩ := (Dual.supportsDual_iff_M_le hf 0 hv).mpr heq.le
    exact ⟨hs,hg,fun j => (fourier_iff ha hp hs (contact ha hp hs)
      hsup (restrict_zeros hsub hz) (f j)).mp (hz j)⟩
  · rintro ⟨hs,hg,hres⟩
    have hL := period_pos hp hs
    have hv : 0 ≤ (m : ℝ)/L := by positivity
    apply le_antisymm _ hl'
    apply (Dual.supportsDual_iff_M_le hf 0 hv).mp
    obtain ⟨hμ,hsup,hz⟩ := hg.dual hL hp (below_period hp hs) 0
    exact ⟨_,hμ,hsup,fun j => (fourier_iff ha hp hs (contact ha hp hs) hsup hz
      (f j)).mpr (hres j)⟩

/-- In the equality case the normalized coefficients, at the translated
grid, give the unique dual probability. -/
theorem selection_law (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hle : ∀ i, a i + a i.rev ≤ L)
    (hf : ∀ j, 0 < f j) (hsub : range a ⊆ range f)
    (he : Dual.M f = (m : ℝ)/L) (c : ℝ) (μ : Measure ℝ) :
    (IsProbabilityMeasure μ ∧
      μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2) ∧
      ∀ j, Dual.fourier μ (f j) = 0) ↔ μ = atomic L c (weights L a) := by
  obtain ⟨hs,hg,hres⟩ := (selection ha hp hle hf hsub).2.mp he
  have hL := period_pos hp hs
  have hu := below_period hp hs
  have hQ := contact ha hp hs
  constructor
  · rintro ⟨hμ,hsup,hz⟩
    exact hQ.eq_atomic hL ha hp hu hsup (restrict_zeros hsub hz)
  · rintro rfl
    obtain ⟨hμ,hsup,hz⟩ := hg.dual hL hp hu c
    exact ⟨hμ,hsup,fun j => (fourier_iff ha hp hs hQ hsup hz (f j)).mpr (hres j)⟩

def largest (a : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => a i + a i.rev)

theorem le_largest (a : Fin m → ℝ) (i : Fin m) : a i + a i.rev ≤ largest a :=
  Finset.le_sup' (fun i => a i + a i.rev) (Finset.mem_univ i)

variable {n : ℕ} [NeZero n] {b : Fin n → ℝ}

def initial (b : Fin n → ℝ) (hm : m ≤ n) (i : Fin m) : ℝ := b (Fin.castLE hm i)

/-- The full bound and equality criterion at any initial segment. -/
theorem initial_segment (hb : StrictMono b) (hp : ∀ i, 0 < b i) (hm : m ≤ n) :
    let a := initial b hm
    let L := largest a
    (m : ℝ)/L ≤ Dual.M b ∧
    (Dual.M b = (m : ℝ)/L ↔ (∀ i, a i + a i.rev = L) ∧ Good L a ∧
      ∀ j, ∃ i, ∃ k : ℤ, b j = a i + k * L) := by
  have ha : StrictMono (initial b hm) := fun _ _ h => hb (show Fin.castLE hm _ < Fin.castLE hm _ from h)
  have hr : range (initial b hm) ⊆ range b := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castLE hm i,rfl⟩
  exact selection ha (fun _ => hp _) (le_largest _) hp hr

end TrigonometricGaps.Pairs
