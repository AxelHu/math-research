import CutOverlaps.PacketGainRowSubtract

/-! A single deterministic translation of the output grid works at
all powers of two. Rounding the logarithmic scale upwards preserves
every resolution lower bound and multiplies the depth by at most two
for nonnegative scales. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

def depth (t : ℝ) := (2:ℕ)^⌈t⌉₊

theorem depth_mono : Monotone depth :=
  fun _ _ le => Nat.pow_le_pow_right (by decide) (Nat.ceil_mono le)

theorem depth_ge (t : ℝ) : Scale.resolution t ≤ (depth t:ℝ) := by
  have b := Scale.resolution_mono (Nat.le_ceil t)
  simpa only [Scale.resolution,Real.rpow_natCast,depth,Nat.cast_pow,
    Nat.cast_ofNat] using b

theorem depth_le {t : ℝ} (nn : 0 ≤ t) : (depth t:ℝ) ≤ 2 * Scale.resolution t := by
  have b := Scale.resolution_mono (Nat.ceil_lt_add_one nn).le
  rw [Scale.resolution,Scale.resolution,Real.rpow_natCast,
    Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one,mul_comm _ (2:ℝ)] at b
  simpa only [depth,Nat.cast_pow,Nat.cast_ofNat,Scale.resolution] using b

theorem precision_le (t : ℝ) : precision t ≤ depth t :=
  Nat.floor_le_of_le (depth_ge t)

namespace Source

abbrev output := Line.point q.f

theorem output_measurable : Measurable q.output := by
  rw [output,point_eq q.model]
  exact measurable_subtype_coe.comp q.model.observation.on_core

theorem choose_phase : ∃ θ : ℝ, ∀ n : ℕ, 2 ≤ n →
    q.paths.real (strip q.output (2^n) θ (radius (2^n))) ≤ 1 / ((2:ℕ)^n:ℕ) := by
  obtain ⟨θ,good⟩ := Phase.fixed q.paths (f := fun x (_ : Unit) => q.output x)
    (fun _ => q.output_measurable)
  refine ⟨θ,fun n hn => ?_⟩
  simpa only [edge,iUnion_const,Fintype.card_unit,Nat.cast_one] using good n hn

def offset := Classical.choose q.choose_phase

theorem rare {t : ℝ} (large : 2 ≤ t) :
    q.paths.real (strip q.output (depth t) q.offset (radius (depth t))) ≤
      1 / (depth t:ℝ) := by
  exact Classical.choose_spec q.choose_phase ⌈t⌉₊ (by
    exact_mod_cast large.trans (Nat.le_ceil t))

def translated (v : ℕ) : Cells q.model.core := by
  let f : q.model.core → ℤ := fun z => digit v q.offset (max 0 (min 1 z.val))
  have meas : Measurable f :=
    (((measurable_const.max (measurable_const.min measurable_subtype_coe)).add_const q.offset).div_const
      (period v)).floor
  refine Cells.byLabel f (fun z => meas (measurableSet_singleton z)) ?_
  refine (Set.finite_Icc (digit v q.offset 0) (digit v q.offset 1)).subset ?_
  rintro _ ⟨z,rfl⟩
  exact ⟨digit_mono _ _ (le_max_left _ _),
    digit_mono _ _ (max_le zero_le_one (min_le_left _ _))⟩

def gate (t : ℝ) := (seen q.model).read (q.translated (depth t))

theorem gate_at (t : ℝ) (w u : Path q.A) :
    u ∈ (q.gate t).atPoint w ↔
      digit (depth t) q.offset (q.output u) = digit (depth t) q.offset (q.output w) := by
  let d := digit (depth t) q.offset
  change d (max 0 (min 1 (q.model.observation.point u).val)) =
    d (max 0 (min 1 (q.model.observation.point w).val)) ↔ _
  simp only [d,output,point_eq q.model,Function.comp_apply,min_eq_right (q.model.coded u).2,
    min_eq_right (q.model.coded w).2,max_eq_right (q.model.coded u).1,max_eq_right (q.model.coded w).1]

end Source
end DistinctPressure.PacketGain
