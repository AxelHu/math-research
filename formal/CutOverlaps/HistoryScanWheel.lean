import CutOverlaps.HistoryScanDraw

/-! Each clock, including the first, may be independently
shifted by a fixed element of its cyclic group. This gives the
same mass to the two powers in each successful pair. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Clock (Dial dialLaw)
open Frame (mark clock)
variable {q : Pack A} {b : A} {s h N : ℕ}

open ProbabilityTheory History.Cylinder
open Clock (marker_mass early early_mass)
namespace Draw
variable (p : Draw q i b s h)

def roll (t : Fin (h+1)) (w : p.Wheel) : p.Wheel := ((w.1.1,w.1.2+t),w.2)

theorem roll_preserving (t : Fin (h+1)) : MeasurePreserving (p.roll t) p.law₁ p.law₁ := by
  have meas : Measurable (p.roll t) := measurable_of_finite _
  refine ⟨meas,Measure.ext_of_singleton fun z => ?_⟩
  have pre : p.roll t ⁻¹' {z} = ({z.1.1} ×ˢ {z.1.2-t}) ×ˢ {z.2} := by
    ext x
    change p.roll t x = z ↔ (x.1.1 = z.1.1 ∧ x.1.2 = z.1.2-t) ∧ x.2 = z.2
    rw [eq_sub_iff_add_eq]
    simp [roll,Prod.ext_iff]
  have shape : ({z} : Set p.Wheel) = ({z.1.1} ×ˢ {z.1.2}) ×ˢ {z.2} := by
    simp only [singleton_prod_singleton]
  have same : coin (h+1) {z.1.2-t} = coin (h+1) {z.1.2} := by
    simp [coin,uniformOn_univ]
  rw [Measure.map_apply meas (measurableSet_singleton _),pre,shape,law₁,dialLaw,
    Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,same]


def spin (j : Fin m → Fin (h+1)) (w : Word p.Wheel m) : Word q.R m :=
  fun t => p.read (p.roll (j t) (w t))

theorem spin_preserving (j : Fin m → Fin (h+1)) :
    MeasurePreserving (p.spin j) (p.joint m) (Scan.law q m) := by
  let f := fun k => p.read ∘ p.roll (j k)
  let d := fun _ : Fin m => p.law₁
  have mp (k : Fin m) : MeasurePreserving (f k) p.law₁ q.ν :=
    p.read_preserving.comp (p.roll_preserving (j k))
  have ind : iIndepFun (fun k (w : Word p.Wheel m) => f k (w k)) (Measure.pi d) :=
    iIndepFun_pi (μ := d) (X := f) fun k => (mp k).measurable.aemeasurable
  have test (k : Fin m) :
      MeasurePreserving (fun w : Word p.Wheel m => f k (w k)) (Measure.pi d) q.ν :=
    (mp k).comp (measurePreserving_eval d k)
  refine ⟨measurable_pi_lambda _ (fun k => (test k).measurable),?_⟩
  have a := (iIndepFun_iff_map_fun_eq_pi_map
    (fun k => (test k).measurable.aemeasurable)).mp ind
  simp_rw [(test _).map_eq] at a
  rw [Scan.law,Clock.row,Clock.row_pi]
  exact a


def first (i : Fin (s+1)) : Set p.Wheel :=
  (({i} : Set (Fin (s+1))) ×ˢ early h) ×ˢ Set.univ

def ready (m : ℕ) (i : Fin (s+1)) : Set (Word p.Wheel m) :=
  Set.pi univ (fun _ => p.first i)

theorem first_mass (i : Fin (s+1)) :
    (1/2:ℝ)^(i.val+2) ≤ p.law₁.real (p.first i) := by
  rw [first,law₁,dialLaw,measureReal_prod_prod,probReal_univ,mul_one,measureReal_prod_prod,
    pow_succ]
  exact mul_le_mul (marker_mass s i) (early_mass h) (by norm_num) measureReal_nonneg

theorem ready_mass (i : Fin (s+1)) (m : ℕ) :
    ((1/2:ℝ)^(i.val+2))^m ≤ (p.joint m).real (p.ready m i) := by
  rw [joint,ready,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (by positivity) (first_mass p i) m

theorem ready_at {i : Fin (s+1)} {w : Word p.Wheel m} (hw : w ∈ p.ready m i) (a : Fin m) :
    (w a).1.1 = i ∧ (w a).1.2.val ≤ h/2 :=
  (hw a (Set.mem_univ _)).1



end Draw

end CutOverlaps.History.Sets.Scan
