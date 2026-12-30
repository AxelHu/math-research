module
public import CommutingLifts.PowerBridgeMinor

/-!
# Regularity of a bilinear equation from two regular elements in the entry ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Corner

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
  (M : ι → κ → R) (u : ι → R) (v : κ → R)

def entries (M : ι → κ → R) := Ideal.span (Set.range fun ij : ι × κ => M ij.1 ij.2)

/-- A translate in one variable forces powers of its coefficient into J. -/
def test (J : Ideal R) (a b : R) := ∀ c, a*c ∈ J → ∃ n : ℕ, b^n * c ∈ J

theorem regular (J : Ideal R) (w : R)
    (hw : w ∈ entries M) (hwJ : ∀ c, w*c ∈ J → c ∈ J)
    (hl : ∀ j i, test J (row M u j) (M i j))
    (hr : ∀ j, test J (phi M u v) (row M u j))
    (c : R) (hc : phi M u v * c ∈ J) : c ∈ J := by
  suffices h : ∃ n : ℕ, w^n * c ∈ J by
    obtain ⟨n, hn⟩ := h
    exact cancel_power J w hwJ c n hn
  refine by_generators (fun ij : ι × κ => M ij.1 ij.2) J c w hw ?_
  rintro ⟨i, j⟩
  obtain ⟨k, hk⟩ := hr j c hc
  exact Shift.force_power J (row M u j) (M i j) (hl j i) k c hk

theorem exchange (w a : R) (hw : ∀ u v, w*u = w*v → u = v)
    (ha : ∀ c, a*c ∈ Ideal.span {w} → c ∈ Ideal.span {w})
    (p : R) (hp : w*p ∈ Ideal.span {a}) : p ∈ Ideal.span {a} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hp
  have hm : a*c ∈ Ideal.span {w} := Ideal.mem_span_singleton.mpr ⟨p, hc.symm⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (ha c hm)
  refine Ideal.mem_span_singleton.mpr ⟨q, hw _ _ ?_⟩
  rw [hc, hq, mul_left_comm]

theorem joint (hr : rankOne M) (p : R)
    (hp : p ∈ Ideal.span (Set.range (col M v))) (j : κ) :
    row M u j * p ∈ Ideal.span {phi M u v} := by
  obtain ⟨w, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_left_comm, ← product M u v hr, ← mul_assoc]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)

/-- If the first-variable test works modulo the column ideal, each entry of M
has a power taking every common relation into the principal product. -/
theorem into_product (hr : rankOne M)
    (testJ : ∀ j i, test (Ideal.span (Set.range (col M v))) (row M u j) (M i j))
    (p : R) (hp : p ∈ Ideal.span (Set.range (row M u)))
    (hq : p ∈ Ideal.span (Set.range (col M v))) (i : ι) (j : κ) :
    ∃ k : ℕ, M i j ^ k * p ∈ Ideal.span {phi M u v} := by
  obtain ⟨c, hc⟩ := multiple M u hr p hp i j
  have hv := (Ideal.span (Set.range (col M v))).mul_mem_left (M i j) hq
  rw [hc] at hv
  obtain ⟨k, hk⟩ := testJ j i c hv
  refine ⟨k+1, ?_⟩
  rw [pow_succ, mul_assoc, hc, mul_left_comm]
  exact joint M u v hr _ hk j

theorem principal (hr : rankOne M)
    (testJ : ∀ j i, test (Ideal.span (Set.range (col M v))) (row M u j) (M i j))
    (w : R) (hw : w ∈ entries M)
    (hw' : ∀ p, w*p ∈ Ideal.span {phi M u v} → p ∈ Ideal.span {phi M u v}) :
    Ideal.span (Set.range (row M u)) ⊓ Ideal.span (Set.range (col M v)) =
    Ideal.span {phi M u v} := by
  apply le_antisymm
  · intro p hp
    obtain ⟨n, hn⟩ := by_generators (fun ij : ι × κ => M ij.1 ij.2)
      (Ideal.span {phi M u v}) p w hw (fun ij => into_product M u v hr testJ p
        hp.1 hp.2 ij.1 ij.2)
    exact cancel_power _ w hw' p n hn
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = phi M u v)
    constructor
    · apply Ideal.mem_span_range_iff_exists_fun.mpr
      exact ⟨v, by simp [phi, mul_comm]⟩
    · apply Ideal.mem_span_range_iff_exists_fun.mpr
      exact ⟨u, (phi_col M u v).symm⟩

end Corner

end PowerBridge

end
end CommutingLifts
