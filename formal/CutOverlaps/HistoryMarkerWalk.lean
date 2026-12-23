import DistinctPressure.StationaryFamily

/-! Finite walks of pullback spaces. The test space need not be
finite dimensional. Only the translated starting space has bounded rank. -/

noncomputable section
open Set Filter Topology Module DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def visit (T : ι → V →ₗ[K] V) (W : Submodule K V) : List ι → Submodule K V
  | [] => W
  | i :: w => (visit T W w).map (T i)

theorem visit_append (T : ι → V →ₗ[K] V) (W : Submodule K V)
    (v w : List ι) : visit T W (v ++ w) = visit T (visit T W w) v := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [List.cons_append,visit,ih,visit]

variable (T : ι → V →ₗ[K] V) [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (mass : ∑ i, p i = 1)

def term : ℕ → Submodule K V → Submodule K V → ℝ
  | 0, W, E => intersectionRank E W
  | n+1, W, E => ∑ i, p i * term n (W.map (T i)) E

include hp mass in
theorem bounds (ht : ∀ i, Function.Injective (T i)) {W : Submodule K V}
    (finite : FiniteDimensional K W) (E : Submodule K V)
    (n : ℕ) : term T p n W E ∈ Icc 0 (finrank K W : ℝ) := by
  induction n generalizing W with
  | zero =>
    rw [term,intersectionRank]
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Submodule.finrank_mono inf_le_right)⟩
  | succ n ih =>
    rw [term]
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (ih (W := W.map (T i))
        inferInstance).1
    calc
      _ ≤ ∑ i, p i * (finrank K W : ℝ) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i).le
        rw [(Submodule.equivMapOfInjective _ (ht i) W).finrank_eq]
        exact (ih inferInstance).2
      _ = _ := by rw [←Finset.sum_mul,mass,one_mul]

include hp in
theorem supermodular {W : Submodule K V} (finite : FiniteDimensional K W)
    (E F : Submodule K V) (n : ℕ) :
    term T p n W E + term T p n W F ≤ term T p n W (E ⊓ F) + term T p n W (E ⊔ F) := by
  induction n generalizing W with
  | zero => exact intersectionRank_supermodular E F W finite
  | succ n ih =>
    simp only [term,←Finset.sum_add_distrib,←mul_add]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ih inferInstance) (hp i).le

theorem shift (ht : ∀ i, Function.Injective (T i)) (W E : Submodule K V)
    (n : ℕ) : term T p (n+1) W E = ∑ i, p i * term T p n W (E.comap (T i)) := by
  induction n generalizing W with
  | zero =>
    simp only [term]
    exact Finset.sum_congr rfl fun i _ => congrArg (p i * ·) (intersectionRank_comap (ht i) E W)
  | succ n ih =>
    rw [term]
    simp_rw [ih,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end CutOverlaps.History.Markers
