import Mathlib.RingTheory.Ideal.Operations

/-! Truncated substitution for several parameters, in a fixed ambient ring.
We compare the induced relations on I^n/I^(n+1). No hypothesis on the
last layer, completeness, or separatedness is needed. -/
namespace PlaneTraces
open Ideal
variable {R : Type*} [CommRing R] {I J J' : Ideal R} {j n : ℕ} {a b : R}

/-- Equality of the degree n kernels through j, in the given coordinates. -/
def SameLayers (I J J' : Ideal R) (j : ℕ) : Prop :=
  ∀ n ≤ j, ∀ x ∈ I^n, x ∈ J ⊔ I^(n+1) ↔ x ∈ J' ⊔ I^(n+1)

/-- The initial parameter acts injectively in the lower degrees. -/
def LowerRegular (I J : Ideal R) (a : R) (j : ℕ) : Prop :=
  ∀ n < j, ∀ x ∈ I^n, a*x ∈ J ⊔ I^(n+1) → x ∈ J ⊔ I^(n+1)

theorem SameLayers.symm (h : SameLayers I J J' j) : SameLayers I J' J j :=
  fun k hk x hx => (h k hk x hx).symm

theorem LowerRegular.transport (reg : LowerRegular I J a j) (h : SameLayers I J J' j)
    (diff : b-a ∈ I) : LowerRegular I J' b j := by
  intro k hk x hx mem
  have lead : b*x - a*x ∈ J' ⊔ I^(k+1) := by
    apply Ideal.mem_sup_right
    rw [← sub_mul, pow_succ']
    exact Ideal.mul_mem_mul diff hx
  apply (h k hk.le x hx).mp
  apply reg k hk x hx
  apply (h k hk.le _ (Ideal.mul_mem_left _ a hx)).mpr
  exact sub_sub_cancel (b*x) (a*x) ▸ (J' ⊔ I^(k+1)).sub_mem mem lead

/-- If a multiple lies in order n modulo the old relations, the multiplier
has a representative of that order. This still holds when n = j. -/
theorem LowerRegular.strict (reg : LowerRegular I J a j) (hn : n ≤ j)
    (x : R) (h : a*x ∈ J ⊔ I^n) : x ∈ J ⊔ I^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (by omega) ((sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ n)) J) h)
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp prev
    have hy' : a*y ∈ J ⊔ I^(n+1) := Ideal.mem_sup_left (Ideal.mul_mem_left _ a hy)
    rw [mul_add] at h
    have hz' := (J ⊔ I^(n+1)).sub_mem h hy'
    rw [add_sub_cancel_left] at hz'
    exact (J ⊔ I^(n+1)).add_mem (Ideal.mem_sup_left hy) (reg n hn z hz hz')

theorem LowerRegular.move (reg : LowerRegular I J a j) (h : SameLayers I J J' j)
    (diff : b-a ∈ I) (hn : n ≤ j) {x : R} (hx : x ∈ I^n)
    (rel : x ∈ (J ⊔ Ideal.span {a}) ⊔ I^(n+1)) :
    x ∈ (J' ⊔ Ideal.span {b}) ⊔ I^(n+1) := by
  rw [sup_right_comm] at rel ⊢
  obtain ⟨w,hw,u,hu,eq⟩ := Submodule.mem_sup.mp rel
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hu
  have hy : a*y ∈ J ⊔ I^n := by
    have hw' : w ∈ J ⊔ I^n := sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ n)) J hw
    have hh := (J ⊔ I^n).sub_mem (Ideal.mem_sup_right hx) hw'
    rwa [← eq, add_sub_cancel_left] at hh
  obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp (reg.strict hn y hy)
  have ha : x-a*z ∈ J ⊔ I^(n+1) := by
    rw [← eq, mul_add, ← add_assoc, add_sub_cancel_right]
    exact (J ⊔ I^(n+1)).add_mem hw (Ideal.mem_sup_left (Ideal.mul_mem_left _ a hv))
  have hi := h n hn _ ((I^n).sub_mem hx (Ideal.mul_mem_left _ a hz)) |>.mp ha
  have lead : b*z - a*z ∈ J' ⊔ I^(n+1) := by
    apply Ideal.mem_sup_right
    rw [← sub_mul, pow_succ']
    exact Ideal.mul_mem_mul diff hz
  have hb := (J' ⊔ I^(n+1)).sub_mem hi lead
  rw [sub_sub_sub_cancel_right] at hb
  exact Submodule.mem_sup.mpr ⟨x-b*z,hb,b*z,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
    sub_add_cancel _ _⟩

theorem SameLayers.step (h : SameLayers I J J' j) (reg : LowerRegular I J a j)
    (diff : b-a ∈ I) : SameLayers I (J ⊔ Ideal.span {a}) (J' ⊔ Ideal.span {b}) j := by
  intro m hm x hx
  have rev : a-b ∈ I := by simpa only [neg_sub] using I.neg_mem diff
  exact ⟨reg.move h diff hm hx, (reg.transport h diff).move h.symm rev hm hx⟩

def impose (J : Ideal R) (f : R × R → R) : List (R × R) → Ideal R
  | [] => J
  | p :: ps => impose (J ⊔ Ideal.span {f p}) f ps

def Admissible (I J : Ideal R) (j : ℕ) : List (R × R) → Prop
  | [] => True
  | (a,b) :: ps => LowerRegular I J a j ∧ b-a ∈ I ∧
      Admissible I (J ⊔ Ideal.span {a}) j ps

/-- The input only concerns the original sequence. After each perturbation
the remaining regularity follows by transport. -/
theorem substitute (ps : List (R × R)) (h : SameLayers I J J' j)
    (reg : Admissible I J j ps) :
    SameLayers I (impose J Prod.fst ps) (impose J' Prod.snd ps) j := by
  induction ps generalizing J J' with
  | nil => exact h
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    obtain ⟨hr,diff,next⟩ := reg
    exact ih (h.step hr diff) next

theorem truncated_substitution (ps : List (R × R)) (reg : Admissible I J j ps) :
    SameLayers I (impose J Prod.fst ps) (impose J Prod.snd ps) j :=
  substitute ps (fun _ _ _ _ => Iff.rfl) reg

/-- The two surviving candidates of degree four both disappear in the
substitution example of Section 3. -/
theorem next_layer_loss (x y z w u : R) (hx : x*x = 0) (hy : y*y = 0)
    (h : x*y + u*(z*w) = 0) : x*z*w*u = 0 ∧ y*z*w*u = 0 := by
  have first := congrArg (fun t => x*t) h
  have second := congrArg (fun t => y*t) h
  change x*(x*y + u*(z*w)) = x*0 at first
  change y*(x*y + u*(z*w)) = y*0 at second
  rw [mul_add, ← mul_assoc, hx, zero_mul, zero_add, mul_zero] at first
  rw [mul_add, mul_comm x y, ← mul_assoc, hy, zero_mul, zero_add, mul_zero] at second
  constructor
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using first
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using second

end PlaneTraces
