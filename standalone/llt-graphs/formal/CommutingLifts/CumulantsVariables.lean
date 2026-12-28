module
public import CommutingLifts.CumulantsSupport
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Free polynomial vectors and the cut exactness criterion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Coordinate

open MvPolynomial

variable {s : ℕ} {K : Type*} [CommRing K]

abbrev Pol (K : Type*) [CommRing K] (s : ℕ) := MvPolynomial (Fin s) K

/-- Set the coordinates strictly before k to zero. -/
def specialize (k : ℕ) : Pol K s →ₐ[K] Pol K s :=
  aeval fun i => if i.val < k then 0 else X i

@[simp]
theorem value (k : ℕ) (i : Fin s) :
    specialize (K := K) k (X i) = if i.val < k then 0 else X i := aeval_X _ _

@[simp]
theorem start (p : Pol K s) : specialize 0 p = p := by
  have h : specialize 0 = AlgHom.id K (Pol K s) :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [h]
  rfl

theorem compose (j k : ℕ) (p : Pol K s) :
    specialize j (specialize k p) = specialize (max j k) p := by
  have h : (specialize j).comp (specialize k) =
      (specialize (K := K) (s := s) (max j k)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, value, value]
    by_cases hj : i.val < j <;> by_cases hk : i.val < k <;>
      simp [value, hj, hk, lt_max_iff]
  exact DFunLike.congr_fun h p

/-- The change between two successive restrictions factors through
multiplication by the new coordinate. -/
theorem coordinate_dvd (i : Fin s) (p : Pol K s) :
    X i ∣ specialize i.val p - specialize (i.val+1) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul, map_mul, value, value]
    by_cases hij : j = i
    · subst j
      simp
    · have h : (j.val < i.val+1) ↔ j.val < i.val := by omega
      rw [if_congr h rfl rfl, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

abbrev coords (K : Type*) [CommRing K] (s k : ℕ) : Pol K s :=
  if h : k < s then X ⟨k,h⟩ else 0

/-- Polynomial vectors vanishing on the first k coordinate hyperplanes
simultaneously. We work over an arbitrary coefficient ring. -/
def vanish (K : Type*) [CommRing K] (s : ℕ) (B : Type*) (k : ℕ) :
    Submodule (Pol K s) (B → Pol K s) where
  carrier := {v | ∀ b, specialize k (v b) = 0}
  zero_mem' b := map_zero _
  add_mem' {a b} ha hb j := by
    rw [Pi.add_apply, map_add, ha j, hb j, add_zero]
  smul_mem' r a ha j := by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, ha j, mul_zero]

variable {B : Type*}

theorem initial : vanish K s B 0 = ⊥ := by
  refine le_bot_iff.mp ?_
  intro v hv
  rw [Submodule.mem_bot]
  funext b
  simpa using hv b

theorem advance (k : ℕ) (v : B → Pol K s) :
    v ∈ vanish K s B (k+1) ↔ ∃ u, v - coords K s k • u ∈ vanish K s B k := by
  constructor
  · intro hv
    by_cases h : k < s
    · have hd : ∀ b, X (⟨k,h⟩ : Fin s) ∣ specialize k (v b) := by
        intro b
        simpa only [hv b, sub_zero] using coordinate_dvd (⟨k,h⟩ : Fin s) (v b)
      choose u hu using hd
      refine ⟨u, ?_⟩
      intro b
      have hb := congrArg (specialize k) (hu b)
      rw [compose, max_self] at hb
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, coords,
        dite_eq_left h, hb, sub_self]
    · have he : specialize k = specialize (K := K) (s := s) (k+1) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [value, ite_eq_left (show i.val < k by omega),
          ite_eq_left (show i.val < k+1 by omega)]
      refine ⟨0, ?_⟩
      rw [smul_zero, sub_zero]
      exact fun b => by rw [he]; exact hv b
  · rintro ⟨u, hu⟩ b
    have hb := congrArg (specialize (k+1)) (hu b)
    rw [compose, max_eq_left (Nat.le_succ k), map_zero, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, map_sub, map_mul] at hb
    have hx : specialize (k+1) (coords K s k) = 0 := by
      unfold coords
      split <;> simp
    rwa [hx, zero_mul, sub_zero] at hb


theorem regular (k : ℕ) (hk : k < s) (v : B → Pol K s)
    (hv : coords K s k • v ∈ vanish K s B k) : v ∈ vanish K s B k := by
  intro b
  have hb := hv b
  rw [Pi.smul_apply, smul_eq_mul, map_mul, coords, dite_eq_left hk, value,
    ite_eq_right (lt_irrefl k)] at hb
  apply (MvPolynomial.isRegular_X (n := (⟨k,hk⟩ : Fin s))).left
  simpa only [mul_zero] using hb

theorem linear_preserves {D : Type*} (f : (B → Pol K s) →ₗ[Pol K s] (D → Pol K s))
    (k : ℕ) (v : B → Pol K s) (hv : v ∈ vanish K s B k) : f v ∈ vanish K s D k := by
  induction k generalizing v with
  | zero =>
    rw [initial, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact (vanish K s D 0).zero_mem
  | succ k ih =>
    obtain ⟨u, hu⟩ := (advance k v).mp hv
    exact (advance k _).mpr ⟨f u, by simpa only [map_sub, map_smul] using ih _ hu⟩

variable {D : ℕ → Type*} (C : Cochains (Pol K s) fun i => D i → Pol K s)

def flag : C.Regular s where
  x := coords K s
  J k i := vanish K s (D i) k
  start _ := initial
  stable k i := linear_preserves (C.d i) k
  step k _ _ := advance k
  cancel k hk _ := regular k hk

/-- The zero color is none, and the s independent colors use the s
polynomial indeterminates. -/
def color : Option (Fin s) → Pol K s
  | none => 0
  | some j => X j

theorem exact (support : C.CutSupport color none)
    (i : ℕ) (hi : i < s) (v : D (i+1) → Pol K s) (hv : C.d (i+1) v = 0) :
    ∃ u, v = C.d i u := by
  apply C.exact_from_cuts (flag C) (y := color) (z := none) rfl _ support i hi v hv
  intro k hk
  refine ⟨some ⟨k,hk⟩, ?_⟩
  simp [flag, color, coords, hk]


end Coordinate

end Cumulants

end
end CommutingLifts
