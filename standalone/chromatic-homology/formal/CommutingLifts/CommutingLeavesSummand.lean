module
public import CommutingLifts.CommutingLeavesOrder
public import Mathlib.Algebra.Field.ZMod

/-!
# A countable direct sum for every prime, with a simultaneous retraction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

variable {p : ℕ} (hp : p.Prime)

abbrev Stream (p : ℕ) := ℕ →₀ ZMod p

def rowHom (k : ℕ) : ZMod p →ₗ[ℤ] Rows :=
  (ZMod.lift p ⟨zmultiplesHom _ (primeRow p k), by
    change (p : ℤ) • primeRow p k = 0
    rw [natCast_zsmul]
    exact killed hp (k+1)⟩).toIntLinearMap

theorem rowHom_cast (k : ℕ) (x : ℤ) :
    rowHom hp k (x : ZMod p) = x • primeRow p k := by
  unfold rowHom
  rw [AddMonoidHom.coe_toIntLinearMap, ZMod.lift_coe]
  rfl

def embed : Stream p →ₗ[ℤ] Rows := Finsupp.lsum ℤ (rowHom hp)

theorem embed_single (k : ℕ) (x : ℤ) :
    embed hp (Finsupp.single k (x : ZMod p)) = x • primeRow p k := by
  rw [embed, Finsupp.lsum_single, rowHom_cast]

include hp in
/-- Each test reads a single coordinate in its one total degree. -/
theorem unit_test (k : ℕ) : ∃ f : Rows →ₗ[ℤ] ZMod p,
    (∀ i j, i+j ≠ p^(k+1) → f (generator i j) = 0) ∧
    (∀ l, f (primeRow p l) = if l=k then 1 else 0) := by
  let := Fact.mk hp
  obtain ⟨t,ht,hn,hd⟩ := unit_position hp (Nat.succ_ne_zero k)
  have ha := coordinate_ok ht hn (hp.dvd_choose_pow ht.ne' hn.ne)
  let unit : ZMod p := ((p^(k+1)).choose t / p : ℕ)
  have hunit : unit ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hd
  refine ⟨unit⁻¹ • extend _ ha, ?_, ?_⟩
  · intro i j h
    simp [coordinate, h]
  · intro l
    rw [primeRow, LinearMap.smul_apply, read_divided ha hn]
    by_cases h : l=k
    · subst l
      rw [ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul]
      exact inv_mul_cancel₀ hunit
    · have hne : p^(l+1) ≠ p^(k+1) := fun he =>
        h (Nat.succ.inj (Nat.pow_right_injective hp.one_lt he))
      rw [ite_eq_right h, ite_eq_right hne, smul_zero]

def sample (k : ℕ) : Rows →ₗ[ℤ] ZMod p := (unit_test hp k).choose

def simultaneous (i j : ℕ) : Stream p :=
  Finsupp.ofSupportFinite (fun k => sample hp k (generator i j)) (by
    refine (finite_toSet (range (i+j+1))).subset ?_
    intro k h
    have hl : k+1 < p^(k+1) := Nat.lt_pow_self hp.one_lt
    simp only [mem_coe, mem_range]
    by_contra he
    exact h ((unit_test hp k).choose_spec.1 i j (by omega)))

theorem simultaneous_apply (i j k : ℕ) :
    simultaneous hp i j k = sample hp k (generator i j) := by
  rw [simultaneous, Finsupp.ofSupportFinite_coe]

theorem simultaneous_ok : Admissible (simultaneous hp) where
  left j := by ext k; simp [simultaneous_apply, generator_ok.left]
  right i := by ext k; simp [simultaneous_apply, generator_ok.right]
  relations n := by
    ext k
    have h := congrArg (sample hp k) (generator_ok.relations n)
    simpa [diagonal, Finsupp.sum_apply, simultaneous_apply] using h

def project : Rows →ₗ[ℤ] Stream p := extend _ (simultaneous_ok hp)

theorem project_coord (x : Rows) (k : ℕ) : project hp x k = sample hp k x := by
  have he : (FunLike.evalLinearMap ℤ (Stream p) k).comp (project hp) = sample hp k := by
    apply rows_ext
    intro i j
    simp [project, simultaneous_apply]
  exact LinearMap.congr_fun he x

theorem project_primeRow (k : ℕ) :
    project hp (primeRow p k) = Finsupp.single k 1 := by
  ext l
  rw [project_coord, Finsupp.single_apply]
  simpa only [sample, eq_comm (a := l) (b := k)] using (unit_test hp l).choose_spec.2 k

theorem splitStream : (project hp).comp (embed hp) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro k v
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective v
  rw [LinearMap.comp_apply, embed_single, map_zsmul, project_primeRow,
    LinearMap.id_apply, Finsupp.smul_single]
  simp

theorem all_primes_Killing :
    ((project hp).comp readKilling).comp (inclusion.comp (embed hp)) = LinearMap.id := by
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (embed hp), splitKilling,
    LinearMap.id_comp, splitStream]

theorem all_primes_adjoint :
    ((project hp).comp readCycles).comp (cycles.comp (embed hp)) = LinearMap.id := by
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (embed hp), splitAdjoint,
    LinearMap.id_comp, splitStream]

end CommutingLeaves

end
end CommutingLifts
