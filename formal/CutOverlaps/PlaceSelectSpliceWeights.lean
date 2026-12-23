import CutOverlaps.PlaceSelectSpliceSlotted
import DistinctPressure.Products

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Normal
open DistinctPressure Pressure

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)


def density (_p : Normal F K D I V i r) (n : ℕ) := gibbs (level F n) (Sets.scale K) (dimH K).toReal

def mass (n : ℕ) (x : ↥(level F n)) := p.density n x

def mean (n : ℕ) := meanLoss (level F n) (p.density n) (Sets.scale K)

theorem mass_pos (x : ↥(level F n)) : 0 < p.mass n x :=
  gibbs_pos (fun _ h => p.core.pos h) x.property _

theorem mass_total (n : ℕ) : ∑ x, p.mass n x = 1 := by
  letI : Nonempty A := ⟨i⟩
  exact (Finset.sum_attach (level F n) (p.density n)).trans
    (gibbs_sum (level_nonempty F n) (fun _ h => p.core.pos h) _)

theorem entropy_level (n : ℕ) :
    CollisionSum.entropy (p.mass n) id = Pressure.entropy (level F n) (p.density n) := by
  rw [CollisionSum.entropy,Pressure.entropy,← Finset.sum_attach (level F n),neg_div,
    div_eq_mul_inv,Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Scale.identity_mass,mass,Pressure.bits]
  ring

theorem gain (hn : 0 < n) :
    pressure K F (dimH K).toReal * n ≤
      CollisionSum.entropy (p.mass n) id - (dimH K).toReal * p.mean n := by
  letI : Nonempty A := ⟨i⟩
  rw [p.entropy_level,mean,density,gibbs_gain (level_nonempty F n) (fun _ h => p.core.pos h)]
  exact p.core.level_gain p.gap.1.le hn

include p in
theorem cap : (dimH K).toReal ≤ 2 := by
  have high := p.gap.2.1
  rcases p.shape with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> linarith

end Normal

end CutOverlaps.History.Sets
