import ConicDetection.NecessityIJ
import ConicDetection.WitnessH
import ConicDetection.WitnessI
import ConicDetection.WitnessJ
import ConicDetection.WitnessK

/-!
# Exact four-copy criterion for every normalized layout

This file connects the four polynomial certificates, the obstruction
for N, and the matching-space test. The reduction of all permutation
sets to these five representatives is a separate finite enumeration.
-/

namespace ConicDetection.Four

open PhaseDetection.Refinement

variable {F : Type*} [Field F] {l : Layout} {q : Sites F} {a b c d e : F}

def Detects (l : Layout) (q : Sites F) : Prop :=
  ∃ X Y, Meets l q X Y ∧ defect (phase F) X Y ≠ 0

private theorem of_coefficients {s x y z : F} (hm : Fits l q s ![x,y,z])
    (hd : delta l q s x y z ≠ 0) : Detects l q :=
  ⟨_, _, hm, by rw [defect_formula]; exact hd⟩

/-- Only the nonvanishing factors are required here, allowing e=d. -/
theorem detects_I (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hce : c ≠ e) (hc : c ≠ 1)
    (h : Chart .I ⟨a,b,c,d,e⟩) : Detects .I ⟨a,b,c,d,e⟩ := by
  obtain ⟨hbc,hde,hd⟩ := h
  apply of_coefficients (fits_I a b c d e hbc hde hd)
  rw [defect_I a b c d e hbc hde hd]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ha) (pow_ne_zero 2 (sub_ne_zero.mpr hce)))
    (pow_ne_zero 2 (sub_ne_zero.mpr hc))

/-- The J witness also survives the identification of the last two sites. -/
theorem detects_J (h2 : (2 : F) ≠ 0) (ha : a ≠ 1) (hb : b ≠ 0) (hd : d ≠ 0)
    (hb' : b ≠ 1) (hd' : d ≠ 1) (hbd : b ≠ d)
    (h : Chart .J ⟨a,b,c,d,e⟩) : Detects .J ⟨a,b,c,d,e⟩ := by
  obtain ⟨hab,hc,he⟩ := h
  apply of_coefficients (fits_J a b c d e hab hc he)
  rw [defect_J a b c d e hab hc he, ← hab]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero h2 hb) hd) (pow_ne_zero 2 (sub_ne_zero.mpr hb')))
      (pow_ne_zero 2 (sub_ne_zero.mpr hd'))) (sub_ne_zero.mpr hbd)) (sub_ne_zero.mpr ha)

theorem sufficient (h2 : (2 : F) ≠ 0) (hs : Good q) (h : Chart l q) : Detects l q := by
  obtain ⟨a,b,c,d,e⟩ := q
  cases l with
  | H =>
    obtain ⟨hd,he⟩ := h
    apply of_coefficients (fits_H a b c d e hd he)
    rw [defect_H a b c d e hd he, show (8 : F) = 2^3 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h2) hs.b0)
      (sub_ne_zero.mpr hs.ac)) (sub_ne_zero.mpr hs.b1)
  | N => exact False.elim h
  | I => exact detects_I h2 hs.a0 hs.ce hs.c1 h
  | J => exact detects_J h2 hs.a1 hs.b0 hs.d0 hs.b1 hs.d1 hs.bd h
  | K =>
    obtain ⟨ha,hb,hd⟩ := h
    apply of_coefficients (fits_K a b c d e ha hb hd)
    rw [defect_K a b c d e ha hb hd, show (4 : F) = 2^2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero 2 h2)) hs.c0) hs.e0) (sub_ne_zero.mpr hs.c1))
      (sub_ne_zero.mpr hs.e1)) (sub_ne_zero.mpr hs.ce)

/-- Field-level criterion, also valid on infinite fields. -/
theorem detects_iff (h2 : (2 : F) ≠ 0) (hs : Good q) : Detects l q ↔ Chart l q :=
  ⟨fun ⟨_, _, hm, hd⟩ => necessary hs hm hd, sufficient h2 hs⟩

variable [Fintype F] {ψ : AddChar F ℂ}

/-- The paired permutation moment for the actual layout on eight distinct sites. -/
theorem effective_layout_iff (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hs : Good q) :
    Effective q.pts (wire l) (wire l) ψ ↔ Chart l q := by
  rw [effective_iff hF hψ, ← detects_iff (Ring.two_ne_zero hF) hs]
  simp only [Detects, meets_iff]

/-- A matching also works on any sublist. This implication allows repeated
coordinates in the original list and imposes no extra derivative constraints. -/
theorem restricted_effective {J : Type*} (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (h : Detects l q) (f : J → Fin 8) :
    Effective (q.pts ∘ f) (wire l ∘ f) (wire l ∘ f) ψ := by
  obtain ⟨X,Y,hm,hd⟩ := h
  exact (effective_iff hF hψ).mpr ⟨X, Y, fun j => (meets_iff _ _ _ _).mp hm (f j), hd⟩

end ConicDetection.Four
