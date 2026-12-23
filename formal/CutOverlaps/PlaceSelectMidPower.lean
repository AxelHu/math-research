import CutOverlaps.PlaceSelectMidBox
import CutOverlaps.PlaceSelectSplitFinal

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Mid
open Shield Cells Decision DistinctPressure DistinctPressure.PacketGain

variable {M B N T v u w j e o J : ℕ} {C α θ ε : ℝ} {q : Pack A}
    {X Y Γ U : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    {κ : Measure X} {ρ : Measure Y} {γ : Measure Γ} {ν : Measure U}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ

omit [Fintype A] in
theorem slices (E : Set (Y × Γ))
    (cap : ∀ y, γ.real {z | (y,z) ∈ E} ≤ C) :
    (ρ.prod γ).real E ≤ C := by
  rw [measureReal_def,Measure.prod_apply (Set.toFinite E).measurableSet,lintegral_fintype]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul]
  refine (Finset.sum_le_sum (fun y _ =>
    mul_le_mul_of_nonneg_right (cap y) (measureReal_nonneg (μ := ρ) (s := {y})))).trans_eq ?_
  rw [←Finset.mul_sum]
  simp

variable {d : Disks.Ground F K D I V i r} {b : ℝ}
    (p : Split.Sep d b) {R V₀ V₁ B₀ : ℕ}

theorem right_thin (P : List A) (z : (p.restart n B₀).X)
    (fits : V₀ + (roof J+1) ≤ B₀) :
    Locate.attr φ (P ++ (p.restart n B₀).word z) ≤ period (V₀*n+(roof J+1)*n) := by
  have lo := (add_le_add (Split.loss_nn d P) (p.restart_cost n B₀ z).1).trans
    (Split.cost_lower d _ _)
  rw [zero_add] at lo
  refine (Split.slope d _ d.origin).2.trans (tolerance_anti (le_trans ?_ lo))
  rw [←Nat.add_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fits) (Nat.cast_nonneg _)

theorem preimage_width {U : List A} {y z : ℂ} (hy : y ∈ I) (hz : z ∈ I)
    (hn : 2 ≤ n) (bound : d.data.maximum ≤ (2:ℝ)^n)
    (short : U.length ≤ R*n) (gap : d.P*R+V₁+2 ≤ V₀)
    (close : dist (run U y) (run U z) ≤ 4*period (V₀*n)) :
    dist y z ≤ period (V₁*n) := by
  have price : d.P*U.length+n ≤ (d.P*R+1)*n := by
    rw [Nat.add_mul,one_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ short) le_rfl
  refine (inverse d price bound _ hy _ hz).trans
    ((mul_le_mul_of_nonneg_left close (by positivity)).trans ?_)
  rw [←mul_assoc,show (4:ℝ) = 2^2 by norm_num,←pow_add]
  apply Locate.pay
  have le := Nat.mul_le_mul_right n gap
  rw [Nat.add_mul,Nat.add_mul] at le
  rw [Nat.add_mul,one_mul]
  omega

theorem right_power (P : Y → List A) (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (hn : 2 ≤ n) (bound : d.data.maximum ≤ (2:ℝ)^n)
    (short : ∀ y, (P y).length ≤ R*n) (gap : d.P*R+V₁+2 ≤ V₀)
    (fits : V₁ ≤ B₀) (pos : 0 ≤ b) (small : b ≤ 2)
    (room : Split.tax d + B₀*(p.extra+Split.tax d)+1 < n)
    (many : ((3*M+roof J+5:ℕ):ℝ) ≤ b*V₁) :
    Locate.Power (ρ.prod (p.restart n B₀).ν)
      (fun y => run (P y.1 ++ (p.restart n B₀).word y.2) 0)
      (V₀*n) (period ((3*M+roof J+1)*n)) := by
  intro z
  apply slices
  intro y
  let X := p.restart n B₀
  let f := fun g => run (X.word g) 0
  let E := {g | dist (run (P y) (f g)) z < 2*period (V₀*n)}
  simp only [RealMultipliers.word_append,Function.comp_apply]
  change X.ν.real E ≤ _
  rcases E.eq_empty_or_nonempty with he | ⟨g,hg⟩
  · rw [he,measureReal_empty]
    exact (period_pos _).le
  have high := p.power B₀ pos small (by omega : 0<n) room (Nat.mul_le_mul_right n fits)
    (fun _ => ⟨0,d.base.zero⟩) (f g)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (high.trans (tolerance_anti ?_))
  · intro j hj
    refine preimage_width (U := P y) (d.stays _ d.origin) (d.stays _ d.origin)
      hn bound (short y) gap ?_
    refine (dist_triangle_right _ _ z).trans ?_
    have u : dist (run (P y) (f j)) z < 2*period (V₀*n) := hj
    have v : dist (run (P y) (f g)) z < 2*period (V₀*n) := hg
    change dist (run (P y) (f j)) z + dist (run (P y) (f g)) z ≤ _
    linarith only [u,v]
  push_cast at many ⊢
  linarith only [mul_le_mul_of_nonneg_right many (Nat.cast_nonneg (α := ℝ) n)]

end Mid

end CutOverlaps.History.Sets
