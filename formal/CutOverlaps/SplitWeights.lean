import CutOverlaps.SplitGroups

/-! Exact conditional weights on a nonempty fiber. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Split

variable {E D : Type*} (p : Law E) (σ : Fin p.size → D)

def mass (t : Tags σ) := ∑ i ∈ group σ t, p.weight i

theorem pos (t : Tags σ) : 0 < mass p σ t :=
  sum_pos (fun i _ => p.positive i) (represented σ t)

theorem total : ∑ t : Tags σ, mass p σ t = 1 :=
  (partition σ p.weight).trans p.one

def fraction (t : Tags σ) (j : Fin (group σ t).card) :=
  p.weight (atIndex σ t j) / mass p σ t

theorem fraction_pos (t : Tags σ) (j : Fin (group σ t).card) :
    0 < fraction p σ t j := div_pos (p.positive _) (pos p σ t)

theorem fraction_sum (t : Tags σ) : ∑ j, fraction p σ t j = 1 := by
  unfold fraction
  rw [←sum_div,at_sum]
  exact div_self (pos p σ t).ne'

def child (t : Tags σ) :=
  Law.build (fraction p σ t) (fraction_pos p σ t) (fraction_sum p σ t)
    (fun j => p.value (atIndex σ t j))

theorem share (t : Tags σ) (j : Fin (group σ t).card) :
    mass p σ t * (child p σ t).weight j = p.weight (atIndex σ t j) := by
  have eq : (child p σ t).weight j = fraction p σ t j :=
    Law.build_weight (fraction p σ t) (fraction_pos p σ t) (fraction_sum p σ t)
      (fun k => p.value (atIndex σ t k)) j
  rw [eq,fraction,mul_div_cancel₀ _ (pos p σ t).ne']

theorem inside (t : Tags σ) (f : Fin p.size → ℝ) :
    mass p σ t * (∑ j, (child p σ t).weight j*f (atIndex σ t j)) =
      ∑ i ∈ group σ t, p.weight i*f i := by
  rw [mul_sum]
  simp_rw [←mul_assoc,share]
  exact at_sum σ t (fun i => p.weight i*f i)

theorem average (f : Fin p.size → ℝ) :
    ∑ t : Tags σ, mass p σ t * (∑ j, (child p σ t).weight j*f (atIndex σ t j)) =
      ∑ i, p.weight i*f i := by
  simp_rw [inside]
  exact partition σ _

end CutOverlaps.Dictionary.Split
