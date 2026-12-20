import DistinctPressure.PressureMetric

/-! An actual monoid of Lipschitz self-maps. Equality of elements means
equality of maps. The least Lipschitz constant supplies the scale in the
finite pressure formulas, including the lower bound for left extension. -/

noncomputable section
namespace DistinctPressure.Pressure

variable (X : Type*) [MetricSpace X]

def lipMonoid : Submonoid (Function.End X) where
  carrier := {f | ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : X, dist (f x) (f y) ≤ K * dist x y}
  one_mem' := by
    refine ⟨1, zero_le_one, ?_⟩
    intro x y
    exact le_of_eq (one_mul (dist x y)).symm
  mul_mem' := by
    rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a*b, mul_nonneg ha hb, ?_⟩
    intro x y
    rw [mul_assoc]
    exact (hf (g x) (g y)).trans (mul_le_mul_of_nonneg_left (hg x y) ha)

abbrev LipEnd := ↥(lipMonoid X)

namespace LipEnd
variable {X}

theorem extensional {f g : LipEnd X} :
    f = g ↔ ∀ x : X, f • x = g • x := by
  constructor
  · rintro rfl x
    rfl
  · intro h
    exact Subtype.ext (funext h)

/-- Bundle a map using any verified Lipschitz bound. Its scale will
be the least possible one, independent of this choice. -/
def ofBound (f : X → X) {k : ℝ} (hk : 0 ≤ k)
    (hf : ∀ x y, dist (f x) (f y) ≤ k * dist x y) : LipEnd X :=
  ⟨f, k, hk, hf⟩

def constants (f : LipEnd X) : Set ℝ :=
  {K | 0 ≤ K ∧ ∀ x y : X, dist (f • x) (f • y) ≤ K * dist x y}

def scale (f : LipEnd X) : ℝ := sInf (constants f)

theorem constants_nonempty (f : LipEnd X) : (constants f).Nonempty := f.property

theorem scale_nonneg (f : LipEnd X) : 0 ≤ scale f :=
  le_csInf (constants_nonempty f) (fun _ h => h.1)

theorem scale_le {f : LipEnd X} {k : ℝ} (hk : 0 ≤ k)
    (hf : ∀ x y : X, dist (f • x) (f • y) ≤ k * dist x y) :
    scale f ≤ k :=
  csInf_le (show BddBelow (constants f) from ⟨0, fun _ h => h.1⟩) ⟨hk, hf⟩

theorem dist_le (f : LipEnd X) (x y : X) :
    dist (f • x) (f • y) ≤ scale f * dist x y := by
  by_cases h : x = y
  · simp [h]
  have hxy := dist_pos.mpr h
  apply (div_le_iff₀ hxy).mp
  exact le_csInf (constants_nonempty f) (fun _ hk => (div_le_iff₀ hxy).mpr (hk.2 x y))

theorem scale_identity [Nontrivial X] : scale (1 : LipEnd X) = 1 := by
  refine le_antisymm (scale_le zero_le_one (fun x y => by simp)) ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have h := dist_le (1 : LipEnd X) x y
  rw [one_smul, one_smul] at h
  exact le_of_mul_le_mul_right ((one_mul (dist x y)).le.trans h) (dist_pos.mpr hxy)

theorem scale_mul_le (f g : LipEnd X) : scale (f*g) ≤ scale f * scale g := by
  refine scale_le (mul_nonneg (scale_nonneg f) (scale_nonneg g)) ?_
  intro x y
  rw [mul_smul, mul_smul, mul_assoc]
  exact (dist_le f (g • x) (g • y)).trans
    (mul_le_mul_of_nonneg_left (dist_le g x y) (scale_nonneg f))

theorem scale_mul_ge {f : LipEnd X} {σ : ℝ} (hσ : 0 < σ)
    (hf : ∀ x y : X, σ * dist x y ≤ dist (f • x) (f • y)) (g : LipEnd X) :
    σ * scale g ≤ scale (f*g) := by
  rw [mul_comm]
  apply (le_div_iff₀ hσ).mp
  refine scale_le (div_nonneg (scale_nonneg _) hσ.le) ?_
  intro x y
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hσ).mpr
  rw [mul_comm]
  exact (hf (g • x) (g • y)).trans (dist_le (f*g) x y)

end LipEnd

/-- Uniform contraction and separation of every pair of points under
each generator. No disjointness between images of different generators
is needed. -/
structure Family where
  letters : Finset (LipEnd X)
  nonempty : letters.Nonempty
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  hi_nonneg : 0 ≤ hi
  hi_lt : hi < 1
  lower : ∀ f ∈ letters, ∀ x y : X, lo * dist x y ≤ dist (f • x) (f • y)
  upper : ∀ f ∈ letters, ∀ x y : X, dist (f • x) (f • y) ≤ hi * dist x y

namespace Family
variable {X} [Nontrivial X] (F : Family X)

def system : System (LipEnd X) where
  letters := F.letters
  nonempty := F.nonempty
  scale := LipEnd.scale
  lo := F.lo
  hi := F.hi
  lo_pos := F.lo_pos
  hi_lt := F.hi_lt
  unit_scale := LipEnd.scale_identity
  generator_upper := fun f hf => LipEnd.scale_le F.hi_nonneg (F.upper f hf)
  prepend_lower := fun f hf => LipEnd.scale_mul_ge F.lo_pos (F.lower f hf)
  submult := LipEnd.scale_mul_le

/-- On an invariant set of diameter at most one all metric hypotheses
of the Hausdorff measure and covering estimates are automatic. -/
theorem realizes {K : Set X}
    (hinv : ∀ z : X, z ∈ K ↔ ∃ f ∈ F.letters, ∃ x ∈ K, f • x = z)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) : F.system.Realizes K where
  back := fun z hz => (hinv z).mp hz
  forward := fun f hf y hy => (hinv _).mpr ⟨f, hf, y, hy, rfl⟩
  unit := hdiam
  lip := fun _ g _ x _ y _ => LipEnd.dist_le g x y

end Family
end DistinctPressure.Pressure
