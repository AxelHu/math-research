import CutOverlaps.ClockPacketWheel

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Pressure.Interval History.Cylinder ProbabilityTheory
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m : ℕ} (p : Draw r f g s h)

def early (h : ℕ) := {t : Fin (h+1) | t.val ≤ h/2}

theorem early_mass (h : ℕ) : (1/2 : ℝ) ≤ (coin (h+1)).real (early h) := by
  let T : Finset (Fin (h+1)) := (early h).toFinset
  let embed : Fin (h/2+1) ↪ Fin (h+1) := Fin.castLEEmb (by omega)
  have bounds : (Finset.univ.map embed) ⊆ T := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    apply Set.mem_toFinset.mpr
    change i.val ≤ h/2
    omega
  have b : h/2+1 ≤ T.card := by simpa using Finset.card_le_card bounds
  have cap : (h:ℝ) + 1 ≤ 2*T.card := by exact_mod_cast (show h+1 ≤ 2*T.card by omega)
  have cost (i : Fin (h+1)) : (coin (h+1)).real {i} = ((h:ℝ)+1)⁻¹ := by
    have gen (s : ℕ) (j : Fin s) : (coin s).real {j} = (s:ℝ)⁻¹ := by
      rw [measureReal_def,coin,uniformOn_univ]
      simp
    rw [gen,Nat.cast_add,Nat.cast_one]
  have eq : early h = ⋃ i ∈ T, ({i} : Set (Fin (h+1))) := by ext; simp [T]
  have dis : (↑T : Set (Fin (h+1))).PairwiseDisjoint (fun i => ({i} : Set (Fin (h+1)))) :=
    fun _ _ _ _ ne => disjoint_singleton.mpr ne
  rw [eq,measureReal_biUnion_finset dis (fun _ _ => measurableSet_singleton _)]
  simp only [cost,Finset.sum_const,nsmul_eq_mul,←div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (h:ℝ)+1)]
  linarith only [cap]

namespace Draw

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

end DistinctPressure.PacketGain.Clock
