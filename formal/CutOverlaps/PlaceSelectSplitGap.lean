import CutOverlaps.PlaceSelectSplitWald

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

theorem inverse (d : Disks.Ground F K D I V i r) (U : List A) (hx : x ∈ I) (hy : y ∈ I) :
    tolerance (charge d U + toll d)*dist x y ≤ dist (run U x) (run U y) := by
  have pos := zero_lt_one.trans_le d.data.large
  have eq : tolerance (toll d) = d.data.maximum⁻¹ := by
    rw [tolerance,Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num)]
    exact congrArg Inv.inv (pow_bits pos)
  rw [Grid.tolerance_add,eq,mul_comm _ d.data.maximum⁻¹,mul_assoc,inv_mul_le_iff₀ pos]
  exact (mul_le_mul_of_nonneg_right (slope d U hy).1 dist_nonneg).trans
    (d.lipschitz U (d.base.sys.sub hy) (d.base.sys.sub hx)).2

theorem diameter (d : Disks.Ground F K D I V i r) (U : List A) (hx : x ∈ I) (hy : y ∈ I) :
    dist (run U x) (run U y) ≤ 2*d.C*d.data.maximum*tolerance (loss φ I U) := by
  have hxy : dist x y ≤ 2*d.C := by
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (d.bound _ (d.base.base hx))
      (d.bound _ (d.base.base hy)))
  refine (d.lipschitz U (d.base.sys.sub hy) (d.base.sys.sub hx)).1.trans ?_
  rw [mul_assoc (2*d.C),mul_comm (2*d.C)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (slope d U hy).2
    (zero_le_one.trans d.data.large)) hxy dist_nonneg
      (mul_nonneg (zero_le_one.trans d.data.large) (tolerance_pos _).le)

namespace Sep
variable (p : Sep d a)

theorem fork (U V W : List A) {i j : p.X} (ne : i ≠ j) (hx : x ∈ I) (hy : y ∈ I) :
    tolerance (charge d (U ++ (p.word i ++ V)) + toll d) ≤
      dist (run (U ++ (p.word i ++ V)) x) (run (U ++ (p.word j ++ W)) y) := by
  have h : (charge d U + toll d) + loss φ I (p.word i) ≤
      charge d (U ++ (p.word i ++ V)) + toll d := by
    unfold charge
    linarith only [cost_lower d U (p.word i ++ V),cost_lower d (p.word i) V,loss_nn d V]
  refine (tolerance_anti h).trans ?_
  rw [Grid.tolerance_add]
  simp only [RealMultipliers.word_append,Function.comp_apply]
  exact (mul_le_mul_of_nonneg_left (p.gap _ _ ne _ (d.stays V hx) _ (d.stays W hy))
    (tolerance_pos _).le).trans (inverse d U (d.stays (p.word i) (d.stays V hx))
      (d.stays (p.word j) (d.stays W hy)))

theorem walk_gap (n k : ℕ) (U : List A) (i j : (p.walk n U k).X) (ne : i ≠ j)
    (hx : x ∈ I) (hy : y ∈ I) :
    tolerance (charge d (U ++ (p.walk n U k).word i)+toll d) ≤
      dist (run (U ++ (p.walk n U k).word i) x) (run (U ++ (p.walk n U k).word j) y) := by
  induction k generalizing U with
  | zero =>
    revert i j
    simp [walk,Draw.unit]
  | succ k ih =>
    revert i j
    rw [walk]
    by_cases below : (n:ℝ) ≤ loss φ I U
    · rw [if_pos below]
      simp [Draw.unit]
    rw [if_neg below]
    rintro ⟨i,s⟩ ⟨j,t⟩ ne
    by_cases e : i = j
    · subst j
      have h := ih (U ++ p.word i) s t (by intro h; subst t; exact ne rfl)
      simp only [List.append_assoc] at h
      exact h
    exact p.fork U ((p.walk n (U ++ p.word i) k).word s)
      ((p.walk n (U ++ p.word j) k).word t) e hx hy

theorem stop_gap (n : ℕ) (i j : (p.stop n).X) (ne : i ≠ j) (hx : x ∈ I) (hy : y ∈ I) :
    tolerance (n+p.extra+2*toll d) ≤
      dist (run ((p.stop n).word i) x) (run ((p.stop n).word j) y) := by
  have h := p.walk_gap n n [] i j ne hx hy
  simp only [List.nil_append] at h
  refine (tolerance_anti ?_).trans h
  unfold charge
  have hi := (p.cost n i).2
  unfold stop at hi
  linarith only [hi]

end Sep
end Split

end CutOverlaps.History.Sets
