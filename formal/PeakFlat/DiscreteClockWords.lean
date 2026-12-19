import PeakFlat.LabeledRenewalPrimitivity
import Mathlib.Tactic.Group

/-! The discrete-group part of the renewal argument. A unit clock
element removes the accumulated scaling. Signed words which generate
the group act transitively on its finite clock kernel and include a
return of signed duration one. -/
noncomputable section
namespace PeakFlat.DiscreteClockWords
open PeakFlat.LabeledRenewalPrimitivity PeakFlat.TransitMarkovKernel
  PeakFlat.PositiveMarkovPowers
variable {G I : Type*} [Group G]

private theorem clock_inv (clk : G→ℤ) (hOne : clk 1=0) (hMul : ∀ x y,clk (x*y)=clk x+clk y)
    (x : G) : clk x⁻¹= -clk x := by
  have h := hMul x x⁻¹
  rw [mul_inv_cancel,hOne] at h
  omega

private theorem clock_nat_power (clk : G→ℤ) (hOne : clk 1=0)
    (hMul : ∀ x y,clk (x*y)=clk x+clk y) (x : G) (n : ℕ) :
    clk (x^n)=(n:ℤ)*clk x := by
  induction n with
  | zero => simp [hOne]
  | succ n ih => rw [pow_succ,hMul,ih,Nat.cast_succ]; ring

private theorem clock_int_power (clk : G→ℤ) (hOne : clk 1=0)
    (hMul : ∀ x y,clk (x*y)=clk x+clk y) (x : G) (n : ℤ) :
    clk (x^n)=n*clk x := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using clock_nat_power clk hOne hMul x n
  | negSucc n =>
    rw [Int.negSucc_eq,zpow_neg,clock_inv clk hOne hMul,←Nat.cast_succ,
      zpow_natCast,clock_nat_power clk hOne hMul]
    simp only [neg_mul]

abbrev K (clk : G→ℤ) := {x:G // clk x=0}

def label (clk : G→ℤ) (hOne : clk 1=0) (hMul : ∀ x y,clk (x*y)=clk x+clk y)
    (A : G) (hA : clk A=1) (g : G) (u : ℤ) (hG : clk g=u) : Equiv.Perm (K clk) where
  toFun k := ⟨A^(-u)*k.val*g,by
    rw [hMul,hMul,clock_int_power clk hOne hMul,hA,k.property,hG]; ring⟩
  invFun k := ⟨A^u*k.val*g⁻¹,by
    rw [hMul,hMul,clock_int_power clk hOne hMul,hA,k.property,clock_inv clk hOne hMul,hG]; ring⟩
  left_inv k := by
    apply Subtype.ext
    change A^u*(A^(-u)*k.val*g)*g⁻¹=k.val
    group
  right_inv k := by
    apply Subtype.ext
    change A^(-u)*(A^u*k.val*g⁻¹)*g=k.val
    group

def wordGroup (g : I→G) : List (I⊕I)→G
  | [] => 1
  | .inl i::w => g i*wordGroup g w
  | .inr i::w => (g i)⁻¹*wordGroup g w

theorem clock_word (clk : G→ℤ) (hOne : clk 1=0) (hMul : ∀ x y,clk (x*y)=clk x+clk y)
    (d : I→ℕ) (g : I→G) (hg : ∀ i,clk (g i)=d i) (w : List (I⊕I)) :
    clk (wordGroup g w)=wordClock d w := by
  induction w with
  | nil => exact hOne
  | cons i w ih =>
    cases i with
    | inl i => simp [wordGroup,wordClock,hMul,hg,ih]
    | inr i => simp [wordGroup,wordClock,hMul,clock_inv clk hOne hMul,hg,ih]

theorem word_action (clk : G→ℤ) (hOne : clk 1=0) (hMul : ∀ x y,clk (x*y)=clk x+clk y)
    (A : G) (hA : clk A=1)
    (d : I→ℕ) (g : I→G) (hg : ∀ i,clk (g i)=d i) (w : List (I⊕I)) (k : K clk) :
    (wordEnd (fun i=>label clk hOne hMul A hA (g i) (d i) (hg i)) w k).val
      = A^(-wordClock d w)*k.val*wordGroup g w := by
  induction w generalizing k with
  | nil => simp [wordEnd,wordClock,wordGroup]
  | cons i w ih =>
    cases i with
    | inl i =>
      rw [wordEnd,ih,wordClock,wordGroup]
      change A^(-wordClock d w)*(A^(-(d i:ℤ))*k.val*g i)*wordGroup g w =
        A^(-((d i:ℤ)+wordClock d w))*k.val*(g i*wordGroup g w)
      group
    | inr i =>
      rw [wordEnd,ih,wordClock,wordGroup]
      change A^(-wordClock d w)*(A^(d i:ℤ)*k.val*(g i)⁻¹)*wordGroup g w =
        A^(-(-(d i:ℤ)+wordClock d w))*k.val*((g i)⁻¹*wordGroup g w)
      group

variable [Fintype I]

theorem discrete_clock_transit_positive
    (clk : G→ℤ) (hOne : clk 1=0) (hMul : ∀ x y,clk (x*y)=clk x+clk y)
    (A : G) (hA : clk A=1) (d : I→ℕ) (g : I→G) (hg : ∀ i,clk (g i)=d i)
    [Fintype (K clk)]
    (hGen : ∀ y,∃ w,wordGroup g w=y) (hd : ∀ i,0<d i) (p : I→ℝ) (hp : ∀ i,0<p i) :
    ∃ D : ℕ,0<D ∧ ∀ n≥D,∀ i j,0<power (kernel d
      (fun i=>label clk hOne hMul A hA (g i) (d i) (hg i)) p) n i j := by
  let R := fun i=>label clk hOne hMul A hA (g i) (d i) (hg i)
  let a : K clk := ⟨1,hOne⟩
  have hTrans (i j : K clk) : ∃ w,wordEnd R w i=j := by
    obtain ⟨w,hW⟩ := hGen (i.val⁻¹*j.val)
    have hC : wordClock d w=0 := by
      rw [←clock_word clk hOne hMul d g hg,hW,hMul,clock_inv clk hOne hMul,i.property,j.property]
      rfl
    refine ⟨w,Subtype.ext ?_⟩
    rw [word_action clk hOne hMul A hA d g hg,hC,hW]
    group
  obtain ⟨w,hW⟩ := hGen A
  have hC : wordClock d w=1 := by rw [←clock_word clk hOne hMul d g hg,hW,hA]
  have hEnd : wordEnd R w a=a := by
    apply Subtype.ext
    rw [word_action clk hOne hMul A hA d g hg,hC,hW]
    dsimp [a]
    group
  exact actual_transit_kernel_positive_power d R p hp hd a hTrans w hEnd hC

#print axioms discrete_clock_transit_positive
end PeakFlat.DiscreteClockWords
