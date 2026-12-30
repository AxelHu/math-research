module
public import CommutingLifts.DoublePassMembership

/-!
# Alternating chains with a common witness and the kernel of the shift
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Board

/-- The j-th vector here is indexed by b+j in the paper. All vectors
after exponent R are extended by zero. A witness is not counted. -/
structure Chain (b : ℕ) (m : ℕ → V) : Prop where
  alt : ∀ j, m j ∈ A.neg
  vanish : ∀ j, R < b+j → m j = 0
  witness : ∃ u, ∀ j, A.x (m j) - m (j+1) = (A.y^(b+j)) u

def chains (b : ℕ) : Submodule K (ℕ → V) where
  carrier := {m | A.Chain b m}
  zero_mem' := by
    refine ⟨fun _ => zero_mem _, fun _ _ => rfl, 0, ?_⟩
    simp
  add_mem' := by
    intro m n (hm : A.Chain b m) (hn : A.Chain b n)
    obtain ⟨u, hu⟩ := hm.witness
    obtain ⟨v, hv⟩ := hn.witness
    refine ⟨fun j => A.neg.add_mem (hm.alt j) (hn.alt j), ?_, u+v, ?_⟩
    · intro j hj
      simp [hm.vanish j hj, hn.vanish j hj]
    · intro j
      rw [Pi.add_apply, Pi.add_apply, map_add, map_add, ← hu, ← hv]
      abel
  smul_mem' := by
    intro t m (hm : A.Chain b m)
    obtain ⟨u, hu⟩ := hm.witness
    refine ⟨fun j => A.neg.smul_mem t (hm.alt j), ?_, t • u, ?_⟩
    · intro j hj
      simp [hm.vanish j hj]
    · intro j
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, ← hu, smul_sub]

theorem in_chains {b : ℕ} {m : ℕ → V} : m ∈ A.chains b ↔ A.Chain b m := Iff.rfl

def minor (a b : ℕ) : Submodule K V :=
  A.neg ⊓ A.box a b ⊓ (range (A.y^b)).comap A.x ⊓ ker (A.y * A.x)

theorem in_minor {a b : ℕ} {m : V} :
    m ∈ A.minor a b ↔ ((m ∈ A.neg ∧ m ∈ A.box a b) ∧
      A.x m ∈ range (A.y^b)) ∧ A.y (A.x m) = 0 := Iff.rfl

def terminal : Submodule K V :=
  A.neg ⊓ (range (A.y^R)).comap A.x

def start (a b : ℕ) : Submodule K (ℕ → V) :=
  A.chains b ⊓ (A.box a b).comap (LinearMap.proj 0)

def stop (b : ℕ) : Submodule K (ℕ → V) :=
  A.chains b ⊓ ker (LinearMap.proj (R-b))

def tailMap : (ℕ → V) →ₗ[K] (ℕ → V) where
  toFun m j := m (j+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tail_stop {a b : ℕ} {m : ℕ → V} (hm : m ∈ A.start a b) :
    tailMap (K := K) m ∈ A.stop b := by
  have h : A.Chain b m := hm.1
  obtain ⟨u, hu⟩ := h.witness
  change A.Chain b (fun j => m (j+1)) ∧ m (R-b+1) = 0
  refine ⟨⟨fun i => h.alt _, fun j hj => h.vanish _ (by omega), A.y u, ?_⟩,
    h.vanish _ (by omega)⟩
  intro j
  rw [hu (j+1), ← add_assoc, pow_succ, mul_apply_eq_comp]

theorem tail_kernel {a b : ℕ} (hb : b ≤ R) :
    ((A.start a b) ⊓ ker tailMap).map (LinearMap.proj 0) = A.minor a b := by
  ext v
  rw [Submodule.mem_map, in_minor]
  constructor
  · rintro ⟨m, ⟨hm, hm'⟩, rfl⟩
    have h : A.Chain b m := hm.1
    have he : ∀ j, m (j+1) = 0 := congrFun (mem_ker.mp hm')
    obtain ⟨u, hu⟩ := h.witness
    have h0 := hu 0
    have h1 := hu 1
    rw [he, sub_zero, add_zero] at h0
    rw [he 0, he 1, map_zero, sub_zero, pow_succ', mul_apply_eq_comp] at h1
    refine ⟨⟨⟨h.alt _, hm.2⟩, u, h0.symm⟩, ?_⟩
    change A.y (A.x (m 0)) = 0
    rw [h0, ← h1]
  · rintro ⟨⟨⟨hv, hv'⟩, u, hu⟩, h0⟩
    let m : ℕ → V := fun j => if j = 0 then v else 0
    refine ⟨m, ⟨⟨A.in_chains.mpr ?_, hv'⟩, ?_⟩, rfl⟩
    · refine ⟨fun j => ?_, fun j hj => ?_, u, fun j => ?_⟩
      · cases j <;> simp [m, hv]
      · simp [m, show j ≠ 0 by omega]
      · cases j with
        | zero => simp [m,hu]
        | succ j =>
          rw [show b + j.succ = j + (b+1) by omega, pow_add, pow_succ' A.y b,
            mul_apply_eq_comp, mul_apply_eq_comp, hu, h0, map_zero]
          simp [m]
    · apply mem_ker.mpr
      funext j
      exact ite_eq_right (t := v) (Nat.succ_ne_zero j)

theorem tail_kernel_inj {m : ℕ → V} (h : m ∈ ker (tailMap (K := K))) (h0 : m 0 = 0) :
    m = 0 := by
  funext j
  cases j with
  | zero => exact h0
  | succ j => exact congrFun (mem_ker.mp h) j

end Board

end DoublePass

end
end CommutingLifts
