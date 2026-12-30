module
public import PriceParity.Cancel

@[expose] public section

/-!
# Reversing every edge of a cycle

The argument needs only two elementary implications on a commutative
monoid. In particular the forward edges themselves supply both common
factors needed in the repeated-cancellation step. No order on the
monoid, dimension assumption or choice of a minimal cycle is needed.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

def RepeatLaw (M : Type*) [AddCommMonoid M] : Prop :=
  ∀ x y z : M, x + z + z = y + z + z → x + z = y + z

def DoubleLaw (M : Type*) [AddCommMonoid M] : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ x y : M, m • x = m • y → 2 • x = 2 • y

variable {M : Type*} [AddCommMonoid M] {x y z : M} {m : ℕ}

lemma RepeatLaw.collapse (hr : RepeatLaw M) (hm : 0 < m)
    (h : x + m • z = y + m • z) : x+z = y+z := by
  induction m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m ih =>
    cases m with
    | zero => simpa using h
    | succ k =>
      apply ih (Nat.succ_pos k)
      rw [succ_nsmul,← add_assoc,← add_assoc]
      rw [succ_nsmul,succ_nsmul,← add_assoc,← add_assoc,← add_assoc,← add_assoc] at h
      exact hr _ _ _ h

lemma cycle_total {v : ℕ → M} (h : ∀ i, x + v i = y + v (i+1)) (k m : ℕ) :
    m • x + v k = m • y + v (k+m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul,succ_nsmul,add_assoc,h k,add_left_comm,ih,
      show k+1+m=k+(m+1) by omega]
    ac_rfl

/-- The two forward edges ending at the current and next vertices can
be read in reverse if the long walk closes at the next vertex. -/
lemma reverse_step (hr : RepeatLaw M) (hd : DoubleLaw M)
    {p a b : M} (h₁ : x+p=y+a) (h₂ : x+a=y+b)
    (hm : 0 < m) (hw : m • x + b = m • y + b) : x+b=y+a := by
  have hm' : m • (x+b) = m • (y+b) := by
    rw [smul_add,smul_add]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [succ_nsmul' b k,← add_assoc,← add_assoc,hw]
  have he := hd m hm (x+b) (y+b) hm'
  rw [two_nsmul,two_nsmul,add_add_add_comm x b x b,
    add_add_add_comm y b y b,← add_assoc,← add_assoc] at he
  have hh := hr _ _ _ he
  have hc : b+x+x=p+x+x := by
    calc
      _ = x+x+b := by ac_rfl
      _ = _ := hh
      _ = y+(y+b) := add_assoc ..
      _ = x+(y+a) := by rw [← h₂]; ac_rfl
      _ = p+x+x := by rw [← h₁]; ac_rfl
  rw [add_comm,hr b p x hc,add_comm,h₁]

theorem reverse_cycle (hr : RepeatLaw M) (hd : DoubleLaw M)
    (hm : 0 < m) (v : ℕ → M) (hp : ∀ i, v (i+m) = v i)
    (h : ∀ i, x + v i = y + v (i+1)) (i : ℕ) : x + v (i+1) = y + v i := by
  have ha := h (i+m-1)
  rw [show i+m-1+1=i+m by omega,hp] at ha
  apply reverse_step hr hd ha (h i) hm
  rw [cycle_total h (i+1) m,hp]


end
end PhasePrices.Parity
