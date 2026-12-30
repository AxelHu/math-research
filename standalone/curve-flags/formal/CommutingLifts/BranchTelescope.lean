module
public import CommutingLifts.BranchGaussian

/-!
# Cancellation on the invariant subspace lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Branch

open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V]
variable {R : Type*} [CommRing R]

variable {A B H W T : Submodule K V}

omit [Fintype K] [Fintype V] in
lemma diff_add (ab : A ≤ B) (bw : B ≤ W) :
    diff W B + diff B A = diff W A := by
  have := Submodule.finrank_mono ab
  have := Submodule.finrank_mono bw
  unfold diff
  omega

theorem alternating_sum (a : R) (aw : A ≤ W) :
    ∑ D ∈ interval A W, term (Fintype.card K : R) a (diff D A) =
        exterior (Fintype.card K : R) a (diff W A) := by
  let q := (Fintype.card K : R)
  induction hn : diff W A using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    rcases aw.eq_or_lt with eq | lt
    · subst W
      have h : interval A A = {A} := by
        ext U
        rw [mem_interval, mem_singleton, and_comm, le_antisymm_iff]
      simp [diff] at hn
      subst n
      simp [h, term, diff]
    obtain ⟨H, ah, hw, e⟩ := hyperplane lt
    have hd : diff H A + 1 = n := (diff_down e ah).symm.trans hn
    have prev := ih (diff H A) (by omega) ah rfl
    rw [← hd, split_sum _ ah hw]
    have recF : exterior q a (diff H A + 1) =
        (1 + a*q^diff H A) * exterior q a (diff H A) := by
      rw [exterior, prod_range_succ, mul_comm, exterior]
    rw [recF, ← prev, mul_sum]
    apply sum_congr rfl
    intro U hu
    obtain ⟨au, uh⟩ := mem_interval.mp hu
    have fibers : ∑ D ∈ extensions U H W, term q a (diff D A) =
        q ^ diff H U * term q a (diff U A + 1) := by
      rw [sum_congr rfl (g := fun _ => term q a (diff U A + 1)) (by
        intro D hd'
        obtain ⟨dw, dh, meet⟩ := mem_extensions.mp hd'
        have j := (rank_jump hw e dw dh).2
        rw [meet] at j
        rw [diff_down j au])]
      rw [sum_const, extensions_card uh hw e, nsmul_eq_mul, Nat.cast_pow]
      rfl
    rw [fibers, term_succ, ← term_shift, ← diff_add au uh, pow_add]
    change term q a _ + q ^ _ * (a * (q ^ _ * term q a _)) =
      (1 + a * (q ^ _ * q ^ _)) * term q a _
    ring

lemma alternating_cancel (R : Type*) [CommRing R]
    (aw : A < W) :
    ∑ D ∈ interval A W, term (Fintype.card K : R) (-1) (diff D A) = 0 := by
  rw [alternating_sum _ aw.le]
  have := Submodule.finrank_strictMono aw
  obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero
    (show diff W A ≠ 0 from Nat.ne_of_gt (Nat.sub_pos_of_lt this))
  rw [eq, exterior_succ]
  simp

/-- Stability under the linear operator on the old Cartier section. -/
def Stable (z : V →ₗ[K] V) (P : Submodule K V) := P ≤ P.comap z

/-- The alphabet (Y−1) on an invariant subspace. The formula vanishes
on a non-invariant subspace, so it may be summed over all subspaces. -/
def cycleWeight (z : V →ₗ[K] V) (Y : R) (U : Submodule K V) :=
  ∑ P ∈ (interval ⊥ U).filter (fun P => U ≤ P.comap z),
    Y ^ finrank K P * term (Fintype.card K : R) (-1) (diff U P)

omit [Fintype V] [Fintype K] [FiniteDimensional K V] in
lemma preimage_step (z : V →ₗ[K] V) (nil : ∀ x, ∃ n : ℕ, z^[n] x = 0)
    (sw : Stable z W) (sp : Stable z A) (lt : A < W) :
    A < W ⊓ A.comap z := by
  refine lt_of_le_not_ge (le_inf lt.le sp) ?_
  intro h
  have back : ∀ n : ℕ, ∀ x ∈ W, z^[n] x ∈ A → x ∈ A := by
    intro n
    induction n with
    | zero => exact fun _ _ hx => hx
    | succ n ih =>
      intro x hx hz
      rw [Function.iterate_succ_apply] at hz
      exact h ⟨hx, ih (z x) (sw hx) hz⟩
  apply lt.not_ge
  intro x hx
  obtain ⟨n, hn⟩ := nil x
  exact back n x hx (hn.symm ▸ A.zero_mem)

lemma interchange {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → β → Prop) [DecidableRel' : ∀ x y, Decidable (p x y)] (f : α → β → R) :
    ∑ x ∈ s, ∑ y ∈ t with p x y, f x y =
    ∑ y ∈ t, ∑ x ∈ s with p x y, f x y := by
  simp_rw [sum_filter]
  rw [sum_comm]

/-- Finite-field form of the complete times inverse-complete cancellation,
proved directly for all nilpotent operators. -/
theorem telescope (z : V →ₗ[K] V) (nil : ∀ x, ∃ n : ℕ, z^[n] x = 0)
    (Y : R) (sw : Stable z W) :
    ∑ U ∈ interval ⊥ W, cycleWeight z Y U = Y ^ finrank K W := by
  let p (U P : Submodule K V) := P ≤ U ∧ U ≤ P.comap z
  let f (U P : Submodule K V) :=
    Y ^ finrank K P * term (Fintype.card K : R) (-1) (diff U P)
  have reform : ∑ U ∈ interval ⊥ W, cycleWeight z Y U =
      ∑ U ∈ interval ⊥ W, ∑ P ∈ (interval ⊥ W).filter (p U), f U P := by
    apply sum_congr rfl
    intro U hu
    have uw := (mem_interval.mp hu).2
    have eq : (interval ⊥ U).filter (fun P => U ≤ P.comap z) =
        (interval ⊥ W).filter (p U) := by
      ext P
      simp only [mem_filter, mem_interval, bot_le, true_and, p]
      exact ⟨fun h => ⟨h.1.trans uw, h⟩, fun h => h.2⟩
    rw [cycleWeight, eq]
  rw [reform, interchange]
  have reform' (P : Submodule K V) :
      (interval ⊥ W).filter (fun U => p U P) = interval P (W ⊓ P.comap z) := by
    ext U
    simp only [mem_filter, mem_interval, p, le_inf_iff, bot_le, true_and]
    tauto
  have eqSum : (∑ P ∈ interval ⊥ W, ∑ U ∈ (interval ⊥ W).filter (fun U => p U P), f U P) =
      ∑ P ∈ interval ⊥ W, ∑ U ∈ interval P (W ⊓ P.comap z), f U P := by
    apply sum_congr rfl
    intro P _
    rw [reform']
  rw [eqSum]
  rw [sum_eq_single W]
  · have eq : interval W (W ⊓ W.comap z) = {W} := by
      ext D
      rw [inf_eq_left.mpr sw, mem_interval, mem_singleton, and_comm, le_antisymm_iff]
    simp [eq, f, term, diff]
  · intro P hp ne
    have lt : P < W := lt_of_le_of_ne (mem_interval.mp hp).2 ne
    by_cases stab : Stable z P
    · have jump := preimage_step z nil sw stab lt
      dsimp [f]
      rw [← mul_sum, alternating_cancel R jump, mul_zero]
    · have emp : interval P (W ⊓ P.comap z) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro D hd
        obtain ⟨pd, du⟩ := mem_interval.mp hd
        exact stab (pd.trans (du.trans inf_le_right))
      simp [emp]
  · simp

end Branch

end
end CommutingLifts
