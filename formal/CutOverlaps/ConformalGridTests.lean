import CutOverlaps.AngleThreshold
import CutOverlaps.ConformalAngularLists
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A Lipschitz detector on a product of real lines. We work directly with finite grids and bounded observables; no differential entropy is needed. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

structure Detector (ι : Type*) [Fintype ι] (n : ℕ) where
  read : (ι → ℝ) → ℝ
  range : ∀ x, read x ∈ Icc 0 1
  lip : ∀ x y, |read x - read y| ≤ 2^n * ‖x-y‖

def bump (n : ℕ) (D : Set (ι → ℝ)) : Detector ι n where
  read x := max 0 (1-(2:ℝ)^n * Metric.infDist x D)
  range x := ⟨le_max_left _ _,max_le zero_le_one
    (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg))⟩
  lip x y := by
    have a := mul_le_mul_of_nonneg_left
      (Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := D))
      (by positivity : 0 ≤ (2:ℝ)^n)
    have b := mul_le_mul_of_nonneg_left
      (Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := D))
      (by positivity : 0 ≤ (2:ℝ)^n)
    rw [dist_comm] at b
    rw [dist_eq_norm] at a b
    have c := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^n) (norm_nonneg (x-y))
    rw [abs_le]
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith

variable {n k : ℕ} {D : Set (ι → ℝ)}

theorem on_set {x : ι → ℝ} (h : x ∈ D) : (bump n D).read x = 1 := by
  simp [bump,Metric.infDist_zero_of_mem h]

theorem nearby {x : ι → ℝ} (p : D.Nonempty) (h : 0 < (bump n D).read x) :
    ∃ y ∈ D, ‖x-y‖ < period n := by
  have r : 0 < 1-(2:ℝ)^n * Metric.infDist x D :=
    (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  have s : Metric.infDist x D < period n := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^n)
    rw [TestGeometry.cancel_period]
    linarith only [r]
  obtain ⟨y,hy,t⟩ := (Metric.infDist_lt_iff p).mp s
  exact ⟨y,hy,(dist_eq_norm _ _).symm.trans_lt t⟩

theorem grid_same (f : X → ι → ℝ) {x y : X} (h : y ∈ (grid n f).atPoint x) :
    ‖f x - f y‖ ≤ period n := by
  apply (pi_norm_le_iff_of_nonneg (period_pos n).le).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  change (fun j => digit n 0 (f y j)) = (fun j => digit n 0 (f x j)) at h
  exact Phase.close (congrFun h.symm i)

omit [Fintype ι] in
theorem grid_refines (f : X → ι → ℝ) (h : n ≤ k) : (grid k f).refines (grid n f) := by
  intro x y hy
  change (fun j => digit k 0 (f y j)) = (fun j => digit k 0 (f x j)) at hy
  exact funext fun i => Phase.nested h (congrFun hy i)

end Pulse

end CutOverlaps.Lorentz
end

/-! An integer approximation to the target translation by greedy descent. A quantitative dual frame is sufficient; neither a choice of square submatrix nor inversion is needed. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

def energy (x : ι → ℝ) := ∑ i, (x i)^2

def dual (x : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun y => ∑ i, x i * y i
  map_add' := by
    intro u v
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem dual_single (x : ι → ℝ) (j : ι) :
    dual x (Pi.single j 1) = x j := by
  change ∑ i, x i * (Pi.single j (1:ℝ) : ι → ℝ) i = x j
  simp [Pi.single_apply]

theorem energy_nn (x : ι → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_upper (x : ι → ℝ) {r : ℝ} (h : ‖x‖ ≤ r) :
    energy x ≤ Fintype.card ι * r^2 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => r^2)
    (fun i _ => ?_)).trans_eq (by simp)
  have a := (norm_le_pi_norm x i).trans h
  rw [Real.norm_eq_abs] at a
  exact sq_le_sq.mpr (a.trans (le_abs_self _))

theorem energy_sub (x y : ι → ℝ) :
    energy (x-y) = energy x + energy y - 2 * dual x y := by
  rw [energy,energy,energy]
  change _ = _ + _ - 2 * ∑ i, x i * y i
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring

theorem energy_add (x y : ι → ℝ) :
    energy (x+y) = energy x + energy y + 2 * dual x y := by
  rw [←sub_neg_eq_add,energy_sub,map_neg]
  have e : energy (-y) = energy y := by simp [energy]
  rw [e,mul_neg,sub_neg_eq_add]

theorem decrease {x y : ι → ℝ} {cost : ℝ}
    (small : energy y ≤ cost) (large : cost ≤ |dual x y|) :
    energy (x-y) + cost ≤ energy x ∨ energy (x+y) + cost ≤ energy x := by
  rw [energy_sub,energy_add]
  rcases abs_cases (dual x y) with ⟨e,_⟩|⟨e,_⟩
  · left
    linarith only [small,large,e]
  right
  linarith only [small,large,e]

end Pulse

end CutOverlaps.Lorentz
end

/-! A finite lattice of test offsets. Distinct offsets cannot meet the same fine report through its one-mesh neighborhood. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

variable {n k : ℕ}

theorem shrink (n k : ℕ) : 2^k * period (n+k) = period n := by
  rw [Nat.add_comm,period,Nat.cast_add,Grid.tolerance_add,←mul_assoc]
  change (2:ℝ)^k * period k * period n = period n
  rw [TestGeometry.cancel_period,one_mul]

theorem thinner {i j : ℕ} (h : i ≤ j) : period j ≤ period i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (le_mul_of_one_le_left (period_pos _).le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n := k))).trans_eq (shrink i k)

def jump (n k : ℕ) (i : ι → Fin (2^k)) : ι → ℝ :=
  fun j => 4 * (i j).val * period (n+k)

theorem jump_bound (n k : ℕ) (i : ι → Fin (2^k)) :
    ‖jump n k i‖ ≤ 4 * period n := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (period_pos _).le)).mpr
  intro j
  have p := period_pos (n+k)
  rw [jump,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [←shrink n k,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (i j).isLt.le) (by norm_num)) p.le

theorem ordered (n k i j : ℕ) (h : i < j) :
    4 * period (n+k) ≤ |4 * (i:ℝ) * period (n+k) - 4 * (j:ℝ) * period (n+k)| := by
  have t : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  refine le_trans ?_ (neg_le_abs _)
  linarith only [mul_le_mul_of_nonneg_right t (period_pos (n+k)).le]

theorem jump_gap (n k : ℕ) {i j : ι → Fin (2^k)} (h : i ≠ j) :
    4 * period (n+k) ≤ ‖jump n k i-jump n k j‖ := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp h
  apply le_trans _ (norm_le_pi_norm _ l)
  rw [Pi.sub_apply,Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hl with p|p
  · exact ordered _ _ _ _ p
  rw [abs_sub_comm]
  exact ordered _ _ _ _ p

theorem unique (f : X → ι → ℝ) (x : ι → ℝ)
    {i j : ι → Fin (2^k)} {y z : X}
    (hy : ‖x + jump n k i - f y‖ < period (n+k))
    (hz : ‖x + jump n k j - f z‖ < period (n+k))
    (eq : (grid (n+k) f).atPoint y = (grid (n+k) f).atPoint z) : i = j := by
  have t := grid_same f (show z ∈ (grid (n+k) f).atPoint y from by rw [eq]; exact Cells.mem _ _)
  by_contra e
  have a := norm_sub_le (x + jump n k i - f z) (x + jump n k j - f z)
  have b := norm_add_le (x + jump n k i - f y) (f y-f z)
  rw [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] at a
  rw [sub_add_sub_cancel] at b
  linarith only [a,b,hy,hz,t,jump_gap n k e,period_pos (n+k)]

end Pulse

end CutOverlaps.Lorentz
end

/-! Choose one fixed mesh gap so that low conditional entropy can be detected by finite-lattice translation tests. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem underfull (q C : ℕ) {η : ℝ} (a : 0 < η) (b : η < q) :
    ∃ (k : ℕ) (δ t : ℝ), 0 < k ∧ 0 < δ ∧ 0 < t ∧
      (C:ℝ) ≤ (2:ℝ)^(q*k) * δ * tolerance t ∧
      ((q:ℝ)-η)*k ≤ (1-2*δ)*t := by
  let δ := η/(4*q)
  have hq := a.trans b
  have p : 0 < δ := by unfold δ; positivity
  have small : tolerance (η/2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (half_pos a))
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (tolerance_pos _).le small).const_mul (C:ℝ)
  rw [mul_zero] at lim
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and (lim.eventually (gt_mem_nhds p))).exists
  have pk : 0 < (k:ℝ) := by exact_mod_cast hk
  have u : 0 < (q:ℝ) - η/2 := by linarith only [b,a]
  refine ⟨k,δ,((q:ℝ)-η/2)*k,hk,p,mul_pos u pk,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (tolerance_pos (k*(η/2)))
    rw [tolerance_power]
    refine h.le.trans_eq ?_
    rw [←tolerance_power,mul_assoc (_*δ),←Grid.tolerance_add,mul_right_comm,
      show ((q:ℝ)-η/2)*k + k*(η/2) = ((q*k:ℕ):ℝ) by push_cast; ring]
    have e : (2:ℝ)^(q*k) * tolerance ((q*k:ℕ):ℝ) = 1 := TestGeometry.cancel_period _
    rw [e,one_mul]
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ pk.le
  have l : 4*δ*q = η := by unfold δ; field_simp
  linarith only [l,mul_pos p a]
end Pulse

end CutOverlaps.Lorentz
end

/-! A coarse detector gap forces a gap along one of the allowed edges. Quantitative dual spanning is tested only at residual coordinates. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

variable {T : Type*} {v : T → ι → ℝ} {r c B β ε δ γ : ℝ}

theorem shrink_energy (pr : 0 < r) (pc : 0 < c) (pe : 0 < ε) (pb : 0 < β)
    (small : Fintype.card ι * B^2 * β ≤ c*ε)
    (top : ∀ i, ‖v i‖ ≤ B*β*r)
    (span : ∀ (L : (ι → ℝ) →ₗ[ℝ] ℝ) (j : ι), ∃ i,
      c*β*r * |L (Pi.single j 1)| ≤ |L (v i)|)
    {x : ι → ℝ} (big : ε*r < ‖x‖) :
    ∃ i, energy (x-v i) + c*ε*β*r^2 ≤ energy x ∨
      energy (x+v i) + c*ε*β*r^2 ≤ energy x := by
  have h := not_le.mpr big
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  rw [Real.norm_eq_abs] at hj
  obtain ⟨i,w⟩ := span (dual x) j
  rw [dual_single] at w
  refine ⟨i,decrease ?_ ?_⟩
  · apply (energy_upper _ (top i)).trans
    linarith only [mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ β*r^2)]
  linarith only [mul_le_mul_of_nonneg_left hj.le (by positivity : 0 ≤ c*β*r),w]

theorem descent (F : (ι → ℝ) → ℝ) {m a cost : ℝ} (p : 0 < cost)
    (good : ∀ x, ‖x‖ ≤ a → F 0 - F x ≤ m)
    (step : ∀ x, a < ‖x‖ → ∃ i,
      energy (x-v i)+cost ≤ energy x ∨ energy (x+v i)+cost ≤ energy x)
    (pg : 0 ≤ γ)
    (flat : ∀ i x, |F x - F (x+v i)| ≤ γ)
    (n : ℕ) (x : ι → ℝ) (fuel : energy x ≤ (n:ℝ)*cost) :
    F 0 - F x ≤ m + (n:ℝ)*γ := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at *
    apply good
    by_contra! h
    obtain ⟨i,t⟩ := step x h
    rcases t with t|t
    · linarith only [p,t,fuel,energy_nn (x-v i)]
    linarith only [p,t,fuel,energy_nn (x+v i)]
  | succ n ih =>
    rw [Nat.cast_succ] at fuel ⊢
    by_cases h : ‖x‖ ≤ a
    · exact (good x h).trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨i,t⟩ := step x (not_le.mp h)
    rcases t with t|t
    · have e := (abs_le.mp (flat i (x-v i))).2
      rw [sub_add_cancel] at e
      linarith only [ih (x-v i) (by linarith only [fuel,t]),e]
    linarith only [ih (x+v i) (by linarith only [fuel,t]),(abs_le.mp (flat i x)).1]

end Pulse

end CutOverlaps.Lorentz
end

/-! An upper bound on visits to the heavy set by a translated finite testing lattice, pointwise in the initial point. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

variable {n k : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ι → ℝ)

theorem heavy_reports (n k : ℕ) (t : ℝ) (x : ι → ℝ) :
    ∃ S : Finset (Set X), S.card * tolerance t ≤ boxes ι 5 ∧
      ∀ y ∈ heavy μ (grid (n+k) f) (grid n f) t,
        ‖x-f y‖ ≤ 5*period n → (grid (n+k) f).atPoint y ∈ S := by
  obtain ⟨V,bd,hit⟩ := tile_cover f x n 5
  let U := V ∩ (grid n f).parts
  let A := children μ (grid (n+k) f) t
  refine ⟨U.biUnion A,?_,?_⟩
  · have b : ∀ W ∈ U, (A W).card * tolerance t ≤ 1 :=
      fun W hW => child_count μ _ _ _ ((grid n f).part_meas (Finset.mem_inter.mp hW).2)
    refine (list_cost U A (tolerance_pos _).le b).trans ?_
    rw [mul_one]
    exact Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans bd)
  intro y hy near
  have h : (grid n f).atPoint y ∈ U := by
    apply Finset.mem_inter.mpr
    refine ⟨hit y ?_,(grid n f).finite.mem_toFinset.mpr (Set.mem_range_self _)⟩
    intro i
    have q := (norm_le_pi_norm _ i).trans near
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm] at q
    simpa only [Nat.cast_ofNat] using q
  exact Finset.mem_biUnion.mpr ⟨_,h,heavy_child hy⟩

theorem visits (n k : ℕ) (t : ℝ) (x : ι → ℝ)
    (p : (heavy μ (grid (n+k) f) (grid n f) t).Nonempty) :
    (∑ i : ι → Fin (2^k), (bump (n+k) (f '' heavy μ (grid (n+k) f) (grid n f) t)).read
      (x + jump n k i)) * tolerance t ≤ boxes ι 5 := by
  let D := heavy μ (grid (n+k) f) (grid n f) t
  let a := fun i : ι → Fin (2^k) => (bump (n+k) (f '' D)).read (x + jump n k i)
  let V := Finset.univ.filter fun i => 0 < a i
  have test : ∀ i ∈ V, ∃ y ∈ D, ‖x + jump n k i - f y‖ < period (n+k) := by
    intro i hi
    obtain ⟨_,⟨y,hy,rfl⟩,q⟩ := nearby (n := n+k) (p.image f)
      (show 0 < a i from (Finset.mem_filter.mp hi).2)
    exact ⟨y,hy,q⟩
  obtain ⟨S,c,hit⟩ := heavy_reports μ f n k t x
  letI : Nonempty X := ⟨p.choose⟩
  choose! y hy gap using test
  have cost : V.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun i => (grid (n+k) f).atPoint (y i))
    · intro i hi
      apply hit _ (hy i hi)
      have r := norm_sub_le (x + jump n k i - f (y i)) (jump n k i)
      rw [show x + jump n k i - f (y i) - jump n k i = x-f (y i) by abel] at r
      linarith only [r,gap i hi,jump_bound n k i,thinner (by omega : n ≤ n+k)]
    intro i hi j hj eq
    exact unique f x (gap i hi) (gap j hj) eq
  have sum : ∑ i, a i ≤ (V.card : ℝ) := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (g := fun i => if 0 < a i then (1:ℝ) else 0) (fun i _ => ?_)).trans_eq ?_
    · dsimp only
      split
      · exact ((bump (n+k) (f '' D)).range _).2
      next h => exact le_of_not_gt h
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact (mul_le_mul_of_nonneg_right (sum.trans (Nat.cast_le.mpr cost))
    (tolerance_pos _).le).trans c
end Pulse

end CutOverlaps.Lorentz
end

/-! A sufficiently deficient finite-grid entropy increment is witnessed by a bounded Lipschitz shift test, with scale and constants explicit. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

variable (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ι → ℝ)
variable {n k : ℕ} {t δ : ℝ}

def response (μ : Measure X) (f : X → ι → ℝ) (T : Detector ι k) (z : ι → ℝ) :=
  ∫ x, T.read (f x + z) ∂μ

theorem response_lipschitz (T : Detector ι k) (u v : ι → ℝ) :
    |response μ f T u - response μ f T v| ≤ 2^k * ‖u-v‖ := by
  rw [response,response,←integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono Integrable.of_finite (integrable_const _) ?_).trans_eq
    (integral_const _ |>.trans (by rw [probReal_univ,one_smul]))
  intro x
  simpa only [add_sub_add_left_eq_sub] using T.lip (f x+u) (f x+v)

theorem zero_response {D : Set X} (n : ℕ) :
    μ.real D ≤ response μ f (bump n (f '' D)) 0 := by
  rw [←integral_indicator_one ((Set.toFinite D).measurableSet)]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro x
  dsimp only
  rw [add_zero]
  by_cases h : x ∈ D
  · rw [Set.indicator_of_mem h,on_set (Set.mem_image_of_mem _ h)]
    exact le_refl _
  rw [Set.indicator_of_notMem h]
  exact ((bump n (f '' D)).range _).1

theorem choose_shift (p : (heavy μ (grid (n+k) f) (grid n f) t).Nonempty)
    (cost : (boxes ι 5:ℝ) ≤ 2^(Fintype.card ι*k) * δ * tolerance t) :
    ∃ v : ι → ℝ, ‖v‖ ≤ 4*period n ∧
      response μ f (bump (n+k) (f '' heavy μ (grid (n+k) f) (grid n f) t)) v ≤ δ := by
  let T := bump (n+k) (f '' heavy μ (grid (n+k) f) (grid n f) t)
  let W := ι → Fin (2^k)
  let g := fun (i : W) (x : X) => T.read (f x + jump n k i)
  have cap : ∫ x, (∑ i : W, g i x) * tolerance t ∂μ ≤ boxes ι 5 := by
    refine (integral_mono Integrable.of_finite (integrable_const (boxes ι 5:ℝ))
      (fun x => visits μ f n k t (f x) p)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  rw [integral_mul_const,integral_finset_sum] at cap
  · by_contra! none
    have h : ∑ _i : W, δ < ∑ i : W, ∫ x, g i x ∂μ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun i _ => none (jump n k i) (jump_bound n k i))
    have card : (Fintype.card W : ℝ) = 2^(Fintype.card ι*k) := by
      simp [W,←pow_mul,mul_comm k (Fintype.card ι)]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card] at h
    exact (mul_lt_mul_of_pos_right h (tolerance_pos t)).not_ge (cap.trans cost)
  exact fun _ _ => Integrable.of_finite

theorem detect (pos : 0 < t) (hδ : 0 < δ)
    (cost : (boxes ι 5:ℝ) ≤ 2^(Fintype.card ι*k) * δ * tolerance t)
    (thin : Cells.entropy μ univ (grid (n+k) f) (grid n f) ≤ (1-2*δ)*t) :
    ∃ (T : Detector ι (n+k)) (v : ι → ℝ),
      ‖v‖ ≤ 4*period n ∧ δ ≤ response μ f T 0 - response μ f T v := by
  have mass := many_heavy pos thin
  have p : (heavy μ (grid (n+k) f) (grid n f) t).Nonempty := by
    by_contra! e
    rw [e,measureReal_empty] at mass
    linarith
  obtain ⟨v,s,b⟩ := choose_shift μ f p cost
  refine ⟨bump (n+k) (f '' heavy μ (grid (n+k) f) (grid n f) t),v,s,le_sub_iff_add_le.mpr ?_⟩
  exact le_trans (by linarith only [b] : _ ≤ 2*δ) (mass.trans (zero_response μ f _))

end Pulse

end CutOverlaps.Lorentz
end

/-! The sign of each greedy correction is free. The resulting witness needs just one actual frame edge and one translation of the detector. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

variable {T : Type*} {v : T → ι → ℝ} {c B β ε δ γ : ℝ} {n k : ℕ}

structure Steps (q k : ℕ) (δ c B β γ : ℝ) where
  ε : ℝ
  m : ℕ
  precision : 0 < ε
  small : q * B^2 * β ≤ c*ε
  fuel : q*16 ≤ (m:ℝ)*(c*ε*β)
  fit : 2^k*ε + m*γ < δ

theorem calibrate (q k : ℕ) (pd : 0 < δ) (pc : 0 < c) (B : ℝ) :
    ∃ β γ : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ Nonempty (Steps q k δ c B β γ) := by
  let ε := δ/4/2^k
  have pe : 0 < ε := by unfold ε; positivity
  let β := min 1 (c*ε/(q*B^2+1))
  have pb : 0 < β := lt_min one_pos (by positivity)
  have small : q * B^2 * β ≤ c*ε := by
    have r := (le_div_iff₀ (by positivity : (0:ℝ) < q*B^2+1)).mp
      (show β ≤ c*ε/(q*B^2+1) from min_le_right ..)
    linarith only [r,pb]
  obtain ⟨m,fuel⟩ := exists_nat_gt (q*16/(c*ε*β))
  let γ := min 1 (δ/4/(m+1))
  have pg : 0 < γ := lt_min one_pos (by positivity)
  refine ⟨β,γ,pb,min_le_left ..,pg,min_le_left ..,⟨ε,m,pe,small,
    ((div_lt_iff₀ (by positivity)).mp fuel).le,?_⟩⟩
  have e := (le_div_iff₀ (by positivity : (0:ℝ) < m+1)).mp
    (show γ ≤ δ/4/(m+1) from min_le_right ..)
  have a : 2^k*ε = δ/4 := by unfold ε; rw [mul_div_cancel₀ _ (by positivity)]
  linarith only [a,e,pg,pd]

theorem sensitive (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ι → ℝ)
    (steps : Steps (Fintype.card ι) k δ c B β γ) (pc : 0 < c) (pb : 0 < β) (pg : 0 < γ)
    (top : ∀ i, ‖v i‖ ≤ B*β*period n)
    (span : ∀ (L : (ι → ℝ) →ₗ[ℝ] ℝ) (j : ι), ∃ i,
      c*β*period n * |L (Pi.single j 1)| ≤ |L (v i)|)
    (test : Detector ι (n+k)) {u : ι → ℝ} (low : ‖u‖ ≤ 4 * period n)
    (gap : δ ≤ response μ f test 0 - response μ f test u) :
    ∃ (i : T) (z : ι → ℝ), γ < |response μ f test z - response μ f test (z+v i)| := by
  by_contra! h
  have pr := period_pos n
  have pe := steps.precision
  have a (x : ι → ℝ) (hx : ‖x‖ ≤ steps.ε * period n) :
      response μ f test 0 - response μ f test x ≤ 2^k*steps.ε := by
    refine (le_abs_self _).trans ((response_lipschitz μ f test 0 x).trans ?_)
    rw [zero_sub,norm_neg]
    apply (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^(n+k))).trans_eq
    rw [add_comm n k,pow_add,mul_mul_mul_comm,TestGeometry.cancel_period]
    ring
  have b := @shrink_energy ι _ T v (period n) c B β steps.ε pr pc pe pb steps.small top span
  have cost : energy u ≤ steps.m * (c*steps.ε*β*period n^2) := by
    apply (energy_upper _ low).trans
    linarith only [mul_le_mul_of_nonneg_right steps.fuel (sq_nonneg (period n))]
  exact steps.fit.not_ge (gap.trans (descent _ (by positivity) a (fun _ hx => b hx)
    pg.le h _ _ cost))

end Pulse

end CutOverlaps.Lorentz
end

/-! Parameters for all scales and all finite laws at once. Poor increment at one level implies visibility of some allowed translation before rounding. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

structure Plan (q C : ℕ) (η c B : ℝ) where
  k : ℕ
  t : ℝ
  δ : ℝ
  β : ℝ
  γ : ℝ
  pk : 0 < k
  pt : 0 < t
  pd : 0 < δ
  pb : 0 < β
  ub : β ≤ 1
  pg : 0 < γ
  ug : γ ≤ 1
  cost : (C:ℝ) ≤ 2^(q*k) * δ * tolerance t
  price : ((q:ℝ)-η)*k ≤ (1-2*δ)*t
  steps : Steps q k δ c B β γ

variable {η c B : ℝ}

theorem prepare (q C : ℕ) (p : 0 < η) (u : η < q) (a : 0 < c) (B : ℝ) :
    Nonempty (Plan q C η c B) := by
  obtain ⟨k,δ,t,pk,pd,pt,h,l⟩ := underfull q C p u
  obtain ⟨β,γ,pb,ub,pg,ug,⟨s⟩⟩ := calibrate q k pd a B
  exact ⟨⟨k,t,δ,β,γ,pk,pt,pd,pb,ub,pg,ug,h,l,s⟩⟩

def move {k : ℕ} (T : Detector ι k) (z : ι → ℝ) : Detector ι k where
  read x := T.read (x+z)
  range x := T.range _
  lip x y := by simpa only [add_sub_add_right_eq_sub] using T.lip (x+z) (y+z)

theorem Plan.needed (s : Plan (Fintype.card ι) (boxes ι 5) η c B)
    (pc : 0 < c) (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ι → ℝ)
    {T : Type*} {v : T → ι → ℝ} {n : ℕ}
    (top : ∀ i, ‖v i‖ ≤ B*s.β*period n)
    (span : ∀ (L : (ι → ℝ) →ₗ[ℝ] ℝ) (j : ι), ∃ i,
      c*s.β*period n * |L (Pi.single j 1)| ≤ |L (v i)|)
    (poor : Cells.entropy μ univ (grid (n+s.k) f) (grid n f) ≤
      ((Fintype.card ι:ℝ)-η)*s.k) :
    ∃ (i : T) (test : Detector ι (n+s.k)),
      s.γ < |(∫ x, test.read (f x) ∂μ) - (∫ x, test.read (f x+v i) ∂μ)| := by
  obtain ⟨test,u,h,g⟩ := detect μ f s.pt s.pd s.cost (poor.trans s.price)
  obtain ⟨i,z,r⟩ := sensitive μ f s.steps pc s.pb s.pg top span test h g
  refine ⟨i,move test z,?_⟩
  simpa only [move,response,add_assoc,add_comm (v i) z] using r

end Pulse

end CutOverlaps.Lorentz
end
