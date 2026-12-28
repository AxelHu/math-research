module
public import CommutingLifts.CumulantsRegular
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Cut annihilators force exactness below the number of variables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

variable {R : Type*} [CommRing R] {V : ℕ → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

namespace Cochains

variable (C : Cochains R V)

/-- A common annihilator, without choosing presentations of cohomology. -/
def ann : Ideal R where
  carrier := {a | C.Killed a}
  zero_mem' i v _ := ⟨0, by rw [zero_smul, map_zero]⟩
  add_mem' {a b} ha hb i v hv := by
    obtain ⟨u, hu⟩ := ha i v hv
    obtain ⟨w, hw⟩ := hb i v hv
    exact ⟨u+w, by rw [add_smul, map_add, hu, hw]⟩
  smul_mem' r a ha i v hv := by
    obtain ⟨u, hu⟩ := ha i v hv
    exact ⟨r • u, by rw [smul_eq_mul, mul_smul, map_smul, hu]⟩

/-- Null homotopies, including ones cleared of denominators, suffice. -/
theorem killed_of_prism (a : R) (K : ∀ i, V (i+1) →ₗ[R] V i)
    (h : ∀ i (v : V (i+1)),
      C.d i (K i v) + K (i+1) (C.d (i+1) v) = a • v) :
    C.Killed a := by
  intro i v hv
  exact ⟨K i v, by simpa only [hv, map_zero, add_zero] using (h i v).symm⟩


variable {ι : Type*}

/-- Unoriented cuts are oriented from the side containing the base color.
Repetitions in the list encode arbitrary powers of differences. -/
def CutSupport (y : ι → R) (z : ι) : Prop :=
  ∀ S : Set ι, z ∈ S → (∃ i, i ∉ S) →
    ∃ L : List (ι × ι), (∀ e ∈ L, e.1 ∈ S ∧ e.2 ∉ S) ∧
      C.Killed (L.map fun e => y e.1 - y e.2).prod

theorem cut_powers {y : ι → R} {z : ι} (hz : y z = 0)
    (support : C.CutSupport y z) (i : ι) : ∃ n : ℕ, C.Killed (y i ^ n) := by
  change y i ∈ C.ann.radical
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  obtain ⟨hle, hp⟩ := hP
  by_contra hi
  let S := {j | y j ∈ P}
  have hz' : z ∈ S := by
    change y z ∈ P
    rw [hz]
    exact P.zero_mem
  obtain ⟨L, hL, hkill⟩ := support S hz' ⟨i, hi⟩
  suffices (L.map fun e => y e.1 - y e.2).prod ∉ P from this (hle hkill)
  clear hkill
  induction L with
  | nil => exact hp.one_notMem
  | cons e L ih =>
    rw [List.map_cons, List.prod_cons]
    apply hp.mul_notMem
    · obtain ⟨ha, hb⟩ := hL e List.mem_cons_self
      intro he
      apply hb
      change y e.2 ∈ P
      simpa using P.sub_mem (show y e.1 ∈ P from ha) he
    · exact ih (fun f hf => hL f (List.mem_cons_of_mem _ hf))

theorem exact_from_cuts {s : ℕ} (F : C.Regular s)
    {y : ι → R} {z : ι} (hz : y z = 0)
    (cover : ∀ k, k < s → ∃ j, y j = F.x k)
    (support : C.CutSupport y z)
    (i : ℕ) (hi : i < s) (v : V (i+1)) (hv : C.d (i+1) v = 0) :
    ∃ u, v = C.d i u := by
  refine F.exact_below ?_ i hi v hv
  intro k hk
  obtain ⟨j, hj⟩ := cover k hk
  rw [← hj]
  exact C.cut_powers hz support j

end Cochains

end Cumulants

end
end CommutingLifts
