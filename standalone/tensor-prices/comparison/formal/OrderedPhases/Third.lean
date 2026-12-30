module

public import OrderedPhases.Rows

@[expose] public section

/-!
# The first two layers need no correction

Modulo the second lower central term, all normalized letters are
powers of u(1). Modulo the third term, the discrepancy from those
powers is central. Thus the derived subgroup of N already lies in
the third term. In particular three isolating sets always suffice.
-/

namespace OrderedPhases.Translation

open scoped commutatorElement

variable {p : ℕ} [NeZero p]

private theorem centralize (x : Ambient (ZMod p))
    (h : ⁅u (1 : ZMod p),x⁆ ∈ lowerCentralSeries _ 2) :
    ∀ y ∈ N (ZMod p), ⁅y,x⁆ ∈ lowerCentralSeries _ 2 := by
  let Z := lowerCentralSeries (Ambient (ZMod p)) 2
  let π := QuotientGroup.mk' Z
  have he (y : Ambient (ZMod p)) : ⁅y,x⁆ ∈ Z ↔ Commute (π y) (π x) := by
    rw [← QuotientGroup.eq_one_iff]
    change π ⁅y,x⁆ = 1 ↔ _
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    rfl
  have h₁ := (he _).mp h
  have hm (n : ℕ) : Commute (π (u (n : ZMod p))) (π x) := by
    induction n with
    | zero => rw [Nat.cast_zero,u_zero,map_one]; exact Commute.one_left _
    | succ n ih =>
      have hc : ⁅A (1 : ZMod p),u (n : ZMod p)⁆ ∈
          lowerCentralSeries (Ambient (ZMod p)) 1 := by
        rw [(cyclic p).first]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (u_mem _)
      have hz : Commute (π ⁅A (1 : ZMod p),u (n : ZMod p)⁆) (π x) := by
        rw [← he]
        unfold Z
        rw [central_step,Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator hc (Subgroup.mem_top _)
      have hu (s : ZMod p) : u (1+s) = u 1 * ⁅A (1 : ZMod p),u s⁆ * u s := by
        rw [commutatorElement_def,conjugate]
        group
      rw [Nat.cast_succ,add_comm,hu,map_mul,map_mul]
      exact (h₁.mul_left hz).mul_left ih
  have hk : N (ZMod p) ≤ (Subgroup.centralizer {π x}).comap π := by
    apply kernel_le
    intro t
    rw [Subgroup.mem_comap,Subgroup.mem_centralizer_singleton_iff]
    simpa only [ZMod.natCast_zmod_val] using hm t.val
  intro y hy
  exact (he y).mpr (Subgroup.mem_centralizer_singleton_iff.mp (hk hy))

theorem derived_third (p : ℕ) [NeZero p] :
    ⁅N (ZMod p),N (ZMod p)⁆ ≤ lowerCentralSeries _ 2 := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have he : ⁅u (1 : ZMod p),u (1 : ZMod p)⁆ ∈ lowerCentralSeries _ 2 := by
    rw [commutatorElement_eq_one_iff_mul_comm.mpr rfl]
    exact Subgroup.one_mem _
  have h := centralize _ he y hy
  have h' : ⁅u (1 : ZMod p),y⁆ ∈ lowerCentralSeries _ 2 := by
    simpa only [commutatorElement_inv] using (lowerCentralSeries _ 2).inv_mem h
  exact centralize y h' x hx

end OrderedPhases.Translation
