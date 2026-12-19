import MultiplicativeConvolutions.SeparatedSubsystemCylinders
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! The stopped subsystem has actual coding limits in the original compact
attractor. Their symbolic prefixes inherit the geometric separation. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactSubsystemCoding
open Filter Set Topology Metric MeasureTheory
open MultiplicativeConvolutions.SeparatedSubsystemCylinders

variable {V : Type*} [MetricSpace V] {E : Set V} {m : ℕ}

def tail (w : ℕ→Fin m) (i : ℕ) : Fin m := w (i+1)

def wordMap (S : Fin m→Similarity E) : ℕ → (ℕ→Fin m) → V → V
  | 0,_,x => x
  | n+1,w,x => (S (w 0)).map (wordMap S n (tail w) x)

theorem prefix_stays (S : Fin m→Similarity E) (n : ℕ) (w : ℕ→Fin m) {x : V} (hx : x∈E) :
    wordMap S n w x∈E := by
  induction n generalizing w with
  | zero => exact hx
  | succ n ih => exact (S (w 0)).stays (ih (tail w))

theorem prefix_dist_upper (S : Fin m→Similarity E) {β : ℝ} (hβ : 0≤β)
    (hS : ∀ j,0≤(S j).ratio ∧ (S j).ratio≤β)
    (n : ℕ) (w : ℕ→Fin m) (x y : V) :
    dist (wordMap S n w x) (wordMap S n w y)≤β^n*dist x y := by
  induction n generalizing w with
  | zero => simp [wordMap]
  | succ n ih =>
    rw [wordMap,wordMap,(S (w 0)).dist_mul,pow_succ',mul_assoc]
    exact mul_le_mul (hS _).2 (ih (tail w)) dist_nonneg hβ

theorem prefix_end (S : Fin m→Similarity E) (n : ℕ) (w : ℕ→Fin m) (x : V) :
    wordMap S (n+1) w x=wordMap S n w ((S (w n)).map x) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change (S (w 0)).map (wordMap S (n+1) (tail w) x) =
      (S (w 0)).map (wordMap S n (tail w) ((S (w (n+1))).map x))
    rw [ih (tail w)]
    rfl

theorem prefix_cauchy (S : Fin m→Similarity E) {β D : ℝ} (hβ : 0≤β) (hβ₁ : β<1)
    (hS : ∀ j,0≤(S j).ratio ∧ (S j).ratio≤β)
    (hD : ∀ x∈E,∀ y∈E,dist x y≤D) (w : ℕ→Fin m) {x : V} (hx : x∈E) :
    CauchySeq (fun n=>wordMap S n w x) := by
  apply cauchySeq_of_le_geometric β D hβ₁
  intro n
  change dist (wordMap S n w x) (wordMap S (n+1) w x)≤_
  rw [prefix_end]
  rw [mul_comm D]
  exact (prefix_dist_upper S hβ hS n w _ _).trans
    (mul_le_mul_of_nonneg_left (hD x hx _ ((S (w n)).stays hx)) (pow_nonneg hβ _))

structure CodingData (E : Set V) (m : ℕ) where
  S : Fin m→Similarity E
  center : V
  center_mem : center∈E
  compact : IsCompact E
  β : ℝ
  β_nonneg : 0≤β
  β_lt_one : β<1
  ratio_bounds : ∀ j,0≤(S j).ratio ∧ (S j).ratio≤β
  D : ℝ
  diameter_bound : ∀ x∈E,∀ y∈E,dist x y≤D

namespace CodingData

variable (C : CodingData E m)

theorem code_exists (w : ℕ→Fin m) :
    ∃ x∈E,Tendsto (fun n=>wordMap C.S n w C.center) atTop (𝓝 x) := by
  have hc := prefix_cauchy C.S C.β_nonneg C.β_lt_one C.ratio_bounds C.diameter_bound w C.center_mem
  exact C.compact.isComplete _ hc (le_principal_iff.mpr
    (eventually_map.mpr (Eventually.of_forall (fun n=>prefix_stays C.S n w C.center_mem))))

def code (w : ℕ→Fin m) : V := (C.code_exists w).choose

theorem code_mem (w : ℕ→Fin m) : C.code w∈E := (C.code_exists w).choose_spec.1

theorem prefix_tendsto (w : ℕ→Fin m) :
    Tendsto (fun n=>wordMap C.S n w C.center) atTop (𝓝 (C.code w)) := (C.code_exists w).choose_spec.2

theorem stepContinuous (j : Fin m) : Continuous (C.S j).map :=
  (LipschitzWith.of_dist_le_mul (K:=⟨(C.S j).ratio,(C.ratio_bounds j).1⟩)
    (fun x y=>((C.S j).dist_mul x y).le)).continuous

theorem code_shift (w : ℕ→Fin m) : C.code w=(C.S (w 0)).map (C.code (tail w)) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr (C.prefix_tendsto w)
  have h2 := ((C.stepContinuous (w 0)).tendsto _).comp (C.prefix_tendsto (tail w))
  exact tendsto_nhds_unique h1 h2

theorem prefix_agreement_of_small_dist {a g : ℝ} (ha : 0<a) (ha₁ : a≤1) (hg : 0<g)
    (hA : ∀ j,a≤(C.S j).ratio)
    (hSep : ∀ i j,i≠j → ∀ x∈E,∀ y∈E,g≤dist ((C.S i).map x) ((C.S j).map y))
    (n : ℕ) (w v : ℕ→Fin m)
    (hNear : dist (C.code w) (C.code v)≤(g/2)*a^n) :
    ∀ i : Fin n,w i=v i := by
  induction n generalizing w v with
  | zero => exact fun i=>Fin.elim0 i
  | succ n ih =>
    have hPow : a^(n+1)≤1 := pow_le_one₀ ha.le ha₁
    have h₀ : w 0=v 0 := by
      by_contra H
      have hSep' := hSep (w 0) (v 0) H (C.code (tail w)) (C.code_mem _)
        (C.code (tail v)) (C.code_mem _)
      rw [←C.code_shift w,←C.code_shift v] at hSep'
      have hh := hNear.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
      linarith only [hSep',hh,hg]
    have h1 : dist (C.code (tail w)) (C.code (tail v))≤(g/2)*a^n := by
      have H := hNear
      rw [C.code_shift w,C.code_shift v,←h₀,(C.S (w 0)).dist_mul] at H
      have H' : a*dist (C.code (tail w)) (C.code (tail v))≤_ :=
        (mul_le_mul_of_nonneg_right (hA _) dist_nonneg).trans H
      rw [pow_succ',mul_left_comm (g/2)] at H'
      exact le_of_mul_le_mul_left H' ha
    intro i
    exact Fin.cases h₀ (fun j=>ih (tail w) (tail v) h1 j) i

theorem prefix_continuous (n : ℕ) : Continuous (fun w=>wordMap C.S n w C.center) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hPair : Continuous (fun p : Fin m×V => (C.S p.1).map p.2) :=
      continuous_prod_of_discrete_left.mpr C.stepContinuous
    have hTail : Continuous (tail : (ℕ→Fin m)→(ℕ→Fin m)) :=
      continuous_pi (fun i=>continuous_apply (i+1))
    exact hPair.comp ((continuous_apply 0).prodMk (ih.comp hTail))

theorem code_measurable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] :
    Measurable C.code :=
  measurable_of_tendsto_metrizable (fun n=>(C.prefix_continuous n).measurable)
    (tendsto_pi_nhds.mpr C.prefix_tendsto)

end CodingData

end MultiplicativeConvolutions.CompactSubsystemCoding
