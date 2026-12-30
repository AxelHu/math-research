module
public import Splitting.Socle

/-!
# From the no-cancellation property of stable Hom to the block rank
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


/-- Counts of strings of lengths one (`s`) and two (`t`), by starting degree
modulo three. A free string is counted separately. -/
structure ShortProfile where
  s₀ : ℕ
  s₁ : ℕ
  s₂ : ℕ
  t₀ : ℕ
  t₁ : ℕ
  t₂ : ℕ

namespace ShortProfile

def weight (u : ShortProfile) : Weight :=
  ((u.s₀ : ℤ) - u.s₂ + u.t₀ - u.t₁, (u.s₁ : ℤ) - u.s₂ + u.t₀ - u.t₂)

def count (u : ShortProfile) : ℤ :=
  (u.s₀ : ℤ) + u.s₁ + u.s₂ + u.t₀ + u.t₁ + u.t₂

def dimension (u : ShortProfile) : ℤ := u.count + u.t₀ + u.t₁ + u.t₂

/-- For each of the three simple strings, at most one parity contributes
to its Euler pairing with this profile. -/
def noCancellation (u : ShortProfile) : Prop :=
  (u.s₀ + u.t₂ = 0 ∨ u.s₁ + u.t₁ = 0) ∧
  (u.s₁ + u.t₀ = 0 ∨ u.s₂ + u.t₂ = 0) ∧
  (u.s₂ + u.t₁ = 0 ∨ u.s₀ + u.t₀ = 0)

theorem string_count (u : ShortProfile) (h : u.noCancellation) :
    u.count = high u.weight - low u.weight := by
  unfold noCancellation at h
  simp only [count, high, low, weight]
  omega

theorem string_dimension (u : ShortProfile) (h : u.noCancellation) :
    u.dimension = u.weight.1 + u.weight.2 - 3 * low u.weight := by
  unfold noCancellation at h
  simp only [dimension, count, low, weight]
  omega

end ShortProfile

/-- The last profile contains only its short strings. Its free strings
have socle dimension one each and each contributes three to the dimension. -/
structure FilteredProfile where
  a : ShortProfile
  b : ShortProfile
  c : ShortProfile
  d : ShortProfile
  last : ShortProfile
  free : ℕ
  aligned : a.noCancellation ∧ b.noCancellation ∧ c.noCancellation ∧
    d.noCancellation ∧ last.noCancellation
  additive : last.weight = a.weight + b.weight + c.weight + d.weight
  size : last.dimension + 3 * (free : ℤ) =
    a.dimension + b.dimension + c.dimension + d.dimension

namespace FilteredProfile

def classVector (x : FilteredProfile) : Four :=
  ⟨x.a.weight, x.b.weight, x.c.weight, x.d.weight⟩

def socleRank (x : FilteredProfile) : ℤ := x.last.count + x.free

theorem socle_formula (x : FilteredProfile) :
    x.socleRank = x.classVector.cost := by
  obtain ⟨ha,hb,hc,hd,hl⟩ := x.aligned
  have hs := x.size
  rw [x.a.string_dimension ha, x.b.string_dimension hb, x.c.string_dimension hc,
    x.d.string_dimension hd, x.last.string_dimension hl, x.additive] at hs
  simp only [Prod.fst_add, Prod.snd_add] at hs
  rw [socleRank, x.last.string_count hl, x.additive]
  simp only [classVector, Four.cost, Four.total]
  omega

theorem sharp_uniform_bounds (x : FilteredProfile) (h : x.classVector.q = 1) :
    x.socleRank ≤ 3 ∧ (x.d.weight = 0 → x.socleRank ≤ 2) := by
  rw [x.socle_formula]
  exact ⟨x.classVector.cost_le_three h, x.classVector.cost_le_two h⟩

end FilteredProfile

end
end PhasePrices.Splitting
