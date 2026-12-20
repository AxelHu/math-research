import DistinctPressure.PressureInterval

/-! A finite list of differentiable real functions, restricted to
the unit interval. The alphabet itself can contain repetitions.
The level sum uses the derivative norm after identifying equal maps. -/

noncomputable section
namespace DistinctPressure.Pressure.Interval
open scoped Classical Pointwise

structure Generators (ι : Type*) where
  map : ι → ℝ → ℝ
  mapsTo : ∀ i, Set.MapsTo (map i) unitInterval unitInterval
  diff : ∀ i, ∀ x ∈ unitInterval, DifferentiableAt ℝ (map i) x
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  hi_lt : hi < 1
  bounds : ∀ i, ∀ x ∈ unitInterval, lo ≤ |deriv (map i) x| ∧ |deriv (map i) x| ≤ hi

namespace Generators
variable {ι : Type*} (G : Generators ι)

def restrict (i : ι) (x : unitInterval) : unitInterval :=
  ⟨G.map i x, G.mapsTo i x.property⟩

theorem extends_map (i : ι) : Extends (G.restrict i) (G.map i) :=
  ⟨fun _ => rfl, G.diff i⟩

theorem lower (i : ι) (x y : unitInterval) :
    G.lo * dist x y ≤ dist (G.restrict i x) (G.restrict i y) := by
  obtain ⟨z, hz⟩ := (G.extends_map i).secant x y
  rw [hz]
  exact mul_le_mul_of_nonneg_right (G.bounds i z z.property).1 dist_nonneg

theorem upper (i : ι) (x y : unitInterval) :
    dist (G.restrict i x) (G.restrict i y) ≤ G.hi * dist x y := by
  obtain ⟨z, hz⟩ := (G.extends_map i).secant x y
  rw [hz]
  exact mul_le_mul_of_nonneg_right (G.bounds i z z.property).2 dist_nonneg

theorem high_nonneg (i : ι) : 0 ≤ G.hi :=
  (abs_nonneg _).trans (G.bounds i 0 (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)).2

def letter (i : ι) : LipEnd unitInterval :=
  LipEnd.ofBound (G.restrict i) (G.high_nonneg i) (G.upper i)

theorem letter_eq_iff (i j : ι) :
    G.letter i = G.letter j ↔ Set.EqOn (G.map i) (G.map j) unitInterval := by
  rw [LipEnd.extensional]
  constructor
  · intro h x hx
    exact congrArg Subtype.val (h ⟨x, hx⟩)
  · intro h x
    exact Subtype.ext (h x.property)

variable [Fintype ι] [Nonempty ι]

def family : Family unitInterval where
  letters := Finset.univ.image G.letter
  nonempty := Finset.univ_nonempty.image _
  lo := G.lo
  hi := G.hi
  lo_pos := G.lo_pos
  hi_lt := G.hi_lt
  hi_nonneg := G.high_nonneg (Classical.arbitrary ι)
  lower := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact G.lower i
  upper := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact G.upper i

theorem mem_letters {f : LipEnd unitInterval} :
    f ∈ G.family.system.letters ↔ ∃ i, G.letter i = f := by
  change f ∈ Finset.univ.image G.letter ↔ _
  simp

private theorem split_step {α : Type*} [Monoid α] (S : System α)
    {n : ℕ} {g : α} (hg : g ∈ S.maps (n+1)) :
    ∃ a ∈ S.letters, ∃ b ∈ S.maps n, a * b = g := by
  rw [System.maps, pow_succ'] at hg
  exact Finset.mem_mul.mp hg

theorem extends_product {n : ℕ} {g : LipEnd unitInterval}
    (hg : g ∈ G.family.system.maps n) :
    ∃ f : ℝ → ℝ, Extends (fun x => g • x) f := by
  induction n generalizing g with
  | zero =>
    have he : g = 1 := Finset.mem_one.mp (by simpa only [System.maps, pow_zero] using hg)
    subst g
    exact ⟨id, fun _ => rfl, fun _ _ => differentiableAt_id⟩
  | succ n ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := split_step _ hg
    obtain ⟨i, rfl⟩ := G.mem_letters.mp ha
    obtain ⟨v, hv⟩ := ih hb
    exact ⟨G.map i ∘ v, (G.extends_map i).compose hv⟩

theorem scale_eq_derivative {n : ℕ} {g : LipEnd unitInterval}
    (hg : g ∈ G.family.system.maps n) :
    G.family.system.scale g = derivativeNorm g := by
  obtain ⟨_, h⟩ := G.extends_product hg
  exact h.scale_eq

/-- This is the derivative partition sum with multiplicities removed. -/
theorem sum_derivatives (s : ℝ) (n : ℕ) :
    G.family.system.Z s n =
      ∑ g ∈ G.family.system.maps n, derivativeNorm g ^ s := by
  apply Finset.sum_congr rfl
  intro g hg
  rw [G.scale_eq_derivative hg]

theorem realizes {K : Set unitInterval}
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z) :
    G.family.system.Realizes K := by
  apply G.family.realizes
  · intro z
    rw [hinv]
    constructor
    · rintro ⟨i, x, hx, rfl⟩
      exact ⟨G.letter i, G.mem_letters.mpr ⟨i, rfl⟩, x, hx, rfl⟩
    · rintro ⟨f, hf, x, hx, rfl⟩
      obtain ⟨i, rfl⟩ := G.mem_letters.mp hf
      exact ⟨i, x, hx, rfl⟩
  · intro x _ y _
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor
    · linarith only [x.property.1, y.property.2]
    · linarith only [x.property.2, y.property.1]

end Generators
end DistinctPressure.Pressure.Interval
