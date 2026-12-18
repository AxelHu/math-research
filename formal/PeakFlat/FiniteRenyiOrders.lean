import PeakFlat.EntropyBarrier
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! For positive occupied weights, true finite Rényi entropy at
orders above one lies between Shannon and the entropy at any
larger integer (or real) order. -/
noncomputable section
namespace PeakFlat.FiniteRenyiOrders
open Finset Set
open PeakFlat.EntropyBarrier
variable {I : Type*}

def renyi (B : Finset I) (p : I→ℝ) (q : ℝ) := -Real.log (∑ i∈B,(p i)^q)/(q-1)

theorem positive_power_mass (B : Finset I) (p : I→ℝ) (q : ℝ)
    (hp : ∀ i∈B,0<p i) (hm : ∑ i∈B,p i=1) :
    0<∑ i∈B,(p i)^q := by
  have hb : B.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hm
  exact sum_pos (fun i hi=>Real.rpow_pos_of_pos (hp i hi) _) hb

theorem renyi_le_shannon (B : Finset I) (p : I→ℝ) {q : ℝ} (hq : 1<q)
    (hp : ∀ i∈B,0<p i) (hm : ∑ i∈B,p i=1) :
    renyi B p q≤entropy B p := by
  have hζ : 0<q-1 := sub_pos.mpr hq
  have H := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t:=B) (w:=p)
    (p:=fun i=>(p i)^(q-1)) (fun i hi=>(hp i hi).le) hm
    (fun i hi=>Real.rpow_pos_of_pos (hp i hi) _)
  have hS : (∑ i∈B,p i • (p i)^(q-1))=∑ i∈B,(p i)^q := by
    apply sum_congr rfl
    intro i hi
    rw [smul_eq_mul]
    calc
      _ = (p i)^((1:ℝ))*(p i)^(q-1) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add (hp i hi),show 1+(q-1)=q by ring]
  have hL : (∑ i∈B,p i • Real.log ((p i)^(q-1)))=(q-1)*∑ i∈B,p i*Real.log (p i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [smul_eq_mul,Real.log_rpow (hp i hi)]
    ring
  rw [hS,hL] at H
  unfold renyi entropy
  apply (div_le_iff₀ hζ).mpr
  nlinarith only [H]

theorem renyi_antitone (B : Finset I) (p : I→ℝ) {q t : ℝ} (hq : 1<q) (hqt : q≤t)
    (hp : ∀ i∈B,0<p i) (hm : ∑ i∈B,p i=1) :
    renyi B p t≤renyi B p q := by
  have ht₀ := sub_pos.mpr (hq.trans_le hqt)
  have hq₀ := sub_pos.mpr hq
  let α := (q-1)/(t-1)
  have hα : 0<α := div_pos hq₀ ht₀
  have hα₁ : α≤1 := (div_le_one ht₀).mpr (by linarith only [hqt])
  have ha : ∀ i∈B,0<(p i)^(t-1) := fun i hi=>Real.rpow_pos_of_pos (hp i hi) _
  have H := (Real.concaveOn_rpow hα.le hα₁).le_map_sum (t:=B) (w:=p)
    (p:=fun i=>(p i)^(t-1)) (fun i hi=>(hp i hi).le) hm
    (fun i hi=>(ha i hi).le)
  have hR (u : ℝ) (i : I) (hi : i∈B) : p i*(p i)^(u-1)=(p i)^u := by
    calc
      _ = (p i)^((1:ℝ))*(p i)^(u-1) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add (hp i hi),show 1+(u-1)=u by ring]
  have hS : (∑ i∈B,p i • (p i)^(t-1))=∑ i∈B,(p i)^t :=
    sum_congr rfl (fun i hi=>hR t i hi)
  have e : (t-1)*α=q-1 := by dsimp [α]; field_simp
  have hL : (∑ i∈B,p i • ((p i)^(t-1))^α)=∑ i∈B,(p i)^q := by
    refine sum_congr rfl (fun i hi=>?_ )
    rw [smul_eq_mul,←Real.rpow_mul (hp i hi).le,e,hR q i hi]
  rw [hS,hL] at H
  have hP := positive_power_mass B p q hp hm
  have hPt := positive_power_mass B p t hp hm
  have hLog := Real.log_le_log hP H
  rw [Real.log_rpow hPt] at hLog
  unfold renyi
  apply (div_le_div_iff₀ ht₀ hq₀).mpr
  have hN := mul_le_mul_of_nonneg_left hLog ht₀.le
  rw [←mul_assoc,e] at hN
  nlinarith only [hN]

#print axioms renyi_le_shannon
#print axioms renyi_antitone
end PeakFlat.FiniteRenyiOrders
