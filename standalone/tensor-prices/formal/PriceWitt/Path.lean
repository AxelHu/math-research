module

public import PriceWitt.Transport
public import PriceSpectrum.Path

/-! Scalar path examples at every admissible degree strictly above the difference bound. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt.Path

open PhasePrices.Polar Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a : ℕ}

open PhasePrices.Spectrum

variable {n d : ℕ}

/-- Assertions about the two degrees, stated without any convention for
taking a minimum when a list of readouts is empty. -/
def Gap {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (L : J → G →+ H) (f : G → UnitAddCircle) (d n : ℕ) : Prop :=
  Local (fun j => axes (d+1) (L j)) (dd (d+1) f) ∧
  DegreeLT (n+1) f ∧ ¬ ∃ g, Local L g ∧ DegreeLT n (f-g)

theorem gap_of_arrays [NeZero a] [Nonempty I] (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a)
    (r : Fin a → I → ℕ) (hr : ∀ b i, r b i < a)
    (he : ∀ i, PosEq p a (∑ t, p ^ r i t) (∑ t, p ^ r 0 t))
    (hm : ∀ k : Fin (d+1) → ℕ, ∃ i : Fin a, ∀ u : I → Fin (d+1), ¬ ∀ j,
      PosEq p a (∑ t, if u t = j then p^(r i t) else 0) (k j))
    (c : J → Fin a × I → K) (hc : Covers p r c) (hb : ∀ j, PathRow p r (c j))
    (b : Fin a) (φ : K →+ UnitAddCircle) (hφ : φ ≠ 0) :
    Gap (fun j => formOf (c j)) (φ ∘ blockValue p r b) d (Fintype.card I) := by
  refine ⟨path_difference ha ha2 hr hc ?_ φ b, path_degree_all ha r hr ?_ c hb b φ hφ⟩
  · intro k hk
    obtain ⟨i,hi⟩ := hm k
    refine ⟨i, fun u hu => hi u fun j => (ExponentsEq.iff_pos ha (hk j)).mp ?_⟩
    convert! hu j using 1
    apply sum_congr rfl
    intro t _
    by_cases ht : u t = j <;> simp [ht]
  intro i t
  rw [ha]
  exact (he i).2.2.trans (he t).2.2.symm

omit hp in
private theorem scalar_size [NeZero a] (hl : d < n) (hu : n ≤ upper p a d) : 2 ≤ a := by
  have ha0 := NeZero.pos a
  by_contra! h
  have ha' : a = 1 := by omega
  subst a
  simp [upper, weighed, evenMarks, rise] at hu
  omega

theorem scalar_path [NeZero a] (ha : Fintype.card K = p^a)
    (hd : 0 < d) (hl : d < n) (hm : n ≡ d [MOD p-1]) (hu : n ≤ upper p a d) :
    ∃ r : Fin a → Fin n → ℕ, (∀ b i, r b i < a) ∧
      ∀ (c : J → Fin a × Fin n → K), Covers p r c → (∀ j, PathRow p r (c j)) →
      ∀ (b : Fin a) (φ : K →+ UnitAddCircle), φ ≠ 0 →
        Gap (fun j => formOf (c j)) (φ ∘ blockValue p r b) d n := by
  have ha2 := scalar_size hl hu
  have : NeZero n := ⟨by omega⟩
  obtain ⟨r,hr,he,hb⟩ := path_arrays hp.out.one_lt hd hl.le hm hu
  refine ⟨r,hr,fun c hc hj b φ hφ => ?_⟩
  simpa only [Fintype.card_fin] using gap_of_arrays ha ha2 r hr he hb c hc hj b φ hφ

/-- A concrete alphabet of nonzero letters. One may retain only the padded
edge letters with any additional sparse letters, by using scalar_path. -/
abbrev Letters (K : Type*) [Field K] (p : ℕ) (r : Fin a → I → ℕ) :=
  {v : Fin a × I → K // v ≠ 0 ∧ PathRow p r v}

omit [Fintype K] [CharP K p] in
theorem letters_cover [Nonempty I] (r : Fin a → I → ℕ) :
    Covers p r (fun j : Letters K p r => j.val) := by
  intro b t h v
  have hz : pad b t v.val ≠ 0 := by
    intro h0
    let i := Classical.arbitrary I
    have hh := congrFun h0 (b,i)
    exact v.property.1 (true,i) (by simpa [pad] using hh)
  exact ⟨⟨_, hz, pad_row h v⟩, 1, (one_smul K _).symm⟩

/-- Realization without any hypotheses on an external readout system. -/
theorem scalar_gap [NeZero a] (ha : Fintype.card K = p^a)
    (hd : 0 < d) (hl : d < n) (hm : n ≡ d [MOD p-1]) (hu : n ≤ upper p a d) :
    ∃ r : Fin a → Fin n → ℕ, (∀ b i, r b i < a) ∧
      ∀ (b : Fin a) (φ : K →+ UnitAddCircle), φ ≠ 0 →
        Gap (fun j : Letters K p r => formOf j.val) (φ ∘ blockValue p r b) d n := by
  have ha2 := scalar_size hl hu
  have : NeZero n := ⟨by omega⟩
  obtain ⟨r,hr,he,hb⟩ := path_arrays hp.out.one_lt hd hl.le hm hu
  refine ⟨r,hr,fun b φ hφ => ?_⟩
  simpa only [Fintype.card_fin] using gap_of_arrays ha ha2 r hr he hb _
    (letters_cover r) (fun j => j.property.2) b φ hφ

end PhasePrices.Witt.Path
