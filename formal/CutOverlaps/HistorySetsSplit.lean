import CutOverlaps.HistorySetsApart
import CutOverlaps.HistorySetsPressure

/-! Distinct alternatives contribute disjoint sums of map weights.
Left cancellation takes place on the domain, before summing. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}

omit [Nonempty A]

theorem left_cancel (hu : u ∈ level F d) :
    Function.Injective (fun a : Function.End Ω => u*a) := by
  intro a b eq
  apply act_ext.mp
  intro z hz
  have h := act_ext.mpr eq hz
  change act (u*a) z = act (u*b) z at h
  rw [act_mul _ _ hz,act_mul _ _ hz] at h
  exact inj F hu (into a hz) (into b hz) h

def mass (F : OpenFamily Ω f) (K : Set ℂ) (s : ℝ) (p : Function.End Ω) (n : ℕ) :=
  ∑ a ∈ level F n, scale K (p*a)^s

theorem singleton_mass (ha : a ∈ level F n) (K : Set ℂ) (s : ℝ) (p : Function.End Ω) :
    scale K (p*a)^s ≤ mass F K s p n :=
  Finset.single_le_sum (f := fun a => scale K (p*a)^s)
    (fun _ _ => Real.rpow_nonneg (scale_nonneg _ _) _) ha

theorem prepend_mass (hu : u ∈ level F d) (K : Set ℂ) (s : ℝ)
    (p : Function.End Ω) (n : ℕ) :
    mass F K s (p*u) n = ∑ a ∈ (level F n).image (fun z => u*z), scale K (p*a)^s := by
  rw [Finset.sum_image (left_cancel hu).injOn]
  simp only [mass,mul_assoc]

theorem split_mass (c : Core F K) (hu : u ∈ level F d) (hv : v ∈ level F d)
    (sep : Apart K u v) (s : ℝ) (p : Function.End Ω) (n : ℕ) :
    mass F K s (p*u) n + mass F K s (p*v) n ≤ mass F K s p (d+n) := by
  let side := fun b : Function.End Ω => (level F n).image (fun z => b*z)
  have disjoint : Disjoint (side u) (side v) := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hw
    obtain ⟨x,hx⟩ := c.live
    have h := act_ext.mpr eq.symm (c.sub hx)
    rw [act_mul _ _ (c.sub hx),act_mul _ _ (c.sub hx)] at h
    exact sep _ (c.maps ha hx) _ (c.maps hb hx) h
  have sub (u : Function.End Ω) (hu : u ∈ level F d) : side u ⊆ level F (d+n) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    rw [level_add]
    exact Finset.mul_mem_mul hu ha
  rw [prepend_mass hu,prepend_mass hv,←Finset.sum_union disjoint]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.union_subset (sub u hu) (sub v hv))
    (fun _ _ _ => Real.rpow_nonneg (scale_nonneg _ _) _)

end CutOverlaps.History.Sets
