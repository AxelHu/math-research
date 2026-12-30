module
public import CommutingLifts.FusionCharactersShortening

/-!
# Reconstruction from the vertex parities and the shortened edge inequalities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

/-- The root has height zero, and a vertex has the parity of its
value minus its correction. -/
def Integral (l z x : Row) : Prop :=
  x 0 = 0 ∧ ∀ a, (mass l z a - corr l z a - x a) % 2 = 0

def half (l z x : Row) (a : ℕ) : ℤ := (mass l z a + x a + corr l z a) / 2

def decode (l z x : Row) : Row :=
  fun j => l j + half l z x (j+1) - half l z x j

variable {l z u x : Row} {n : ℕ} {r s : ℤ}

theorem label_integral (l u z : Row) : Integral l z (label l u z) := by
  refine ⟨label_zero l u z, fun a => ?_⟩
  unfold label
  rw [mass_add l u z]
  omega

theorem half_label (l u z : Row) (a : ℕ) : half l z (label l u z) a = mass l u a := by
  unfold half label
  rw [mass_add l u z]
  omega

theorem decode_label (l u z : Row) : decode l z (label l u z) = u := by
  ext j
  unfold decode
  rw [half_label, half_label, mass_succ]
  omega

theorem Integral.mass_eq (h : Integral l z x) (a : ℕ) :
    mass l (decode l z x) a = half l z x a := by
  induction a with
  | zero => simp [mass, half, h.1, corr, before]
  | succ a ih =>
    rw [mass_succ, ih]
    unfold decode
    omega

theorem Integral.label_decode (h : Integral l z x) : label l (decode l z x) z = x := by
  ext j
  have sum := mass_add l (decode l z x) z j
  have eq := h.mass_eq j
  have par := h.2 j
  unfold label
  unfold half at eq
  omega

theorem Integral.steps (h : Integral l z x) (v : Vertical l z x)
    (h₀ : ∀ j ≥ n, l j = 0) (h₁ : ∀ j ≥ n, z j = 0)
    (hm : mass l z n = r+s) (hx : x n = r-s) :
    Step n r l (decode l z x) ∧ Step n s (decode l z x) z := by
  have hv := (vertical_iff l (decode l z x) z).mp (by rw [h.label_decode]; exact v)
  have tail (j : ℕ) (hj : j ≥ n) : decode l z x j = 0 := by
    have ha := (hv.1 j).1
    have hb := (hv.2 j).1
    rw [h₀ j hj] at ha
    rw [h₁ j hj] at hb
    omega
  have ca : Step n (mass l (decode l z x) n) l (decode l z x) :=
    ⟨hv.1, h₀, tail, rfl⟩
  have cb : Step n (mass (decode l z x) z n) (decode l z x) z :=
    ⟨hv.2, tail, h₁, rfl⟩
  have size := label_end ca cb
  rw [h.label_decode] at size
  exact ⟨{ca with size := by omega}, {cb with size := by omega}⟩

end FusionCharacters

end
end CommutingLifts
