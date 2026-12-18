import MultiplicativeConvolutions.EncodedBlockLaw
import MultiplicativeConvolutions.FullSpareResampling
import MultiplicativeConvolutions.SpareFixedPointExchange

/-! All blocks beginning with one of the two prescribed reversed
letters are paired, irrespective of the remaining letters. The
translation gap is the same for every suffix of every block. -/
noncomputable section
namespace MultiplicativeConvolutions.BlockedFrontExchange
open Set Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.OriginalBlockAlphabet
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.SpareInvolutionLaw
open MultiplicativeConvolutions.RevealedLabelSparseNoise
open MultiplicativeConvolutions.InfiniteSparseFourier
open scoped ENNReal

variable {m h : ℕ} [NeZero m] {E : Set ℝ}

def first (hh : 1<h) : Fin h := ⟨0,zero_lt_one.trans hh⟩
def second (hh : 1<h) : Fin h := ⟨1,hh⟩

theorem first_ne_second (hh : 1<h) : first hh≠second hh := by
  intro he
  exact Nat.zero_ne_one (congrArg Fin.val he)

def frontPerm (hh : 1<h) : Equiv.Perm (Fin h) := Equiv.swap (first hh) (second hh)

def active (a b : Fin m) (hh : 1<h) (w : Fin h→Fin m) : Prop :=
  (w (first hh)=a ∧ w (second hh)=b) ∨ (w (first hh)=b ∧ w (second hh)=a)

instance (a b : Fin m) (hh : 1<h) (w : Fin h→Fin m) :
    Decidable (active a b hh w) := by unfold active; infer_instance

def frontSwap (a b : Fin m) (hh : 1<h) (w : Fin h→Fin m) : Fin h→Fin m :=
  if active a b hh w then w ∘ frontPerm hh else w

omit [NeZero m] in
theorem active_frontPerm (a b : Fin m) (hh : 1<h) (w : Fin h→Fin m) :
    active a b hh (w ∘ frontPerm hh) ↔ active a b hh w := by
  simp only [active,Function.comp_apply,frontPerm,Equiv.swap_apply_left,Equiv.swap_apply_right]
  tauto

omit [NeZero m] in
theorem frontSwap_involutive (a b : Fin m) (hh : 1<h) :
    Function.Involutive (frontSwap a b hh) := by
  intro w
  by_cases hw : active a b hh w
  · have hw' := (active_frontPerm a b hh w).mpr hw
    simp only [frontSwap,if_pos hw,if_pos hw']
    funext j
    simp [frontPerm]
  · simp [frontSwap,hw]

def frontEquiv (a b : Fin m) (hh : 1<h) : Equiv.Perm (Fin h→Fin m) :=
  (frontSwap_involutive a b hh).toPerm _

def isAlternate (a b : Fin m) (hh : 1<h) (w : Fin h→Fin m) : Bool :=
  decide (w (first hh)=b ∧ w (second hh)=a)

omit [NeZero m] in
theorem frontEquiv_preserves_mass (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (a b : Fin m) (hh : 1<h) (w : Fin h→Fin m) :
    (Measure.pi (fun _ : Fin h=>μ)) {frontEquiv a b hh w}=(Measure.pi (fun _ : Fin h=>μ)) {w} := by
  change (Measure.pi (fun _ : Fin h=>μ)) {frontSwap a b hh w}=_
  by_cases hw : active a b hh w
  · rw [frontSwap,if_pos hw,equal_probability_reversal]
  · rw [frontSwap,if_neg hw]

theorem blockSlope_eq_prod (s : Fin m→ℝ) (w : Fin h→Fin m) :
    blockSlope s w=∏ i,s (w i) := by
  rw [blockSlope,prefixSlope,←Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl (fun i _=>by simp [extendBlock,i.2])

theorem frontEquiv_slope (s : Fin m→ℝ) (a b : Fin m) (hh : 1<h) (w : Fin h→Fin m) :
    blockSlope s (frontEquiv a b hh w)=blockSlope s w := by
  change blockSlope s (frontSwap a b hh w)=_
  rw [blockSlope_eq_prod,blockSlope_eq_prod]
  by_cases hw : active a b hh w
  · rw [frontSwap,if_pos hw]
    exact Equiv.prod_comp (frontPerm hh) (fun j=>s (w j))
  · rw [frontSwap,if_neg hw]

theorem frontPerm_preserves_suffix (hh : 1<h) (w : Fin h→Fin m) (n : ℕ) :
    extendBlock (w ∘ frontPerm hh) (2+n)=extendBlock w (2+n) := by
  by_cases hn : 2+n<h
  · have h0 : (⟨2+n,hn⟩ : Fin h)≠first hh := by
      intro he
      have H := congrArg Fin.val he
      simp [first] at H
    have h1 : (⟨2+n,hn⟩ : Fin h)≠second hh := by
      intro he
      have H := congrArg Fin.val he
      simp [second] at H
      omega
    simp [extendBlock,hn,frontPerm,Equiv.swap_apply_of_ne_of_ne h0 h1]
  · simp [extendBlock,hn]

theorem blockShift_swap_gap (C : CodingData E m) (t s : Fin m→ℝ)
    (hC : ∀ i z,(C.S i).map z=t i+s i*z)
    (a b : Fin m) (hh : 1<h) (w : Fin h→Fin m)
    (h₀ : w (first hh)=a) (h₁ : w (second hh)=b) :
    blockShift C (w ∘ frontPerm hh) =
      blockShift C w+((t b+s b*t a)-(t a+s a*t b)) := by
  have h₂ : 2+(h-2)=h := by omega
  have w0 : extendBlock w 0=a := by simpa [extendBlock,first,show 0<h by omega] using h₀
  have w1 : extendBlock w 1=b := by simpa [extendBlock,second,hh] using h₁
  have w0' : extendBlock (w ∘ frontPerm hh) 0=b := by
    simpa [extendBlock,frontPerm,first,second,show 0<h by omega] using h₁
  have w1' : extendBlock (w ∘ frontPerm hh) 1=a := by
    simpa [extendBlock,frontPerm,first,second,hh] using h₀
  have hTail : (fun j=>extendBlock (w ∘ frontPerm hh) (2+j))=
      (fun j=>extendBlock w (2+j)) := funext (frontPerm_preserves_suffix hh w)
  unfold blockShift
  have split (v : ℕ→Fin m) : wordMap C.S h v 0=
      wordMap C.S 2 v (wordMap C.S (h-2) (fun j=>v (2+j)) 0) := by
    rw [←wordMap_add,h₂]
  simp only [split,hTail]
  simp only [wordMap,CompactSubsystemCoding.tail,zero_add,w0,w1,w0',w1',hC]
  ring

theorem oriented_block_shift_gap (C : CodingData E m) (t s : Fin m→ℝ)
    (hC : ∀ i z,(C.S i).map z=t i+s i*z)
    {a b : Fin m} (hab : a≠b) (hh : 1<h) (w : Fin h→Fin m) :
    blockShift C (if isAlternate a b hh w then w else frontEquiv a b hh w) =
      blockShift C (if isAlternate a b hh w then frontEquiv a b hh w else w) +
        (if active a b hh w then (t b+s b*t a)-(t a+s a*t b) else 0) := by
  classical
  change blockShift C (if isAlternate a b hh w then w else frontSwap a b hh w) = _
  by_cases hw : active a b hh w
  · rcases hw with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · have hAlt : isAlternate a b hh w=false := by simp [isAlternate,h₀,hab]
      simpa [hAlt,frontEquiv,frontSwap,active,h₀,h₁] using blockShift_swap_gap C t s hC a b hh w h₀ h₁
    · have hAlt : isAlternate a b hh w=true := by simp [isAlternate,h₀,h₁]
      have H := blockShift_swap_gap C t s hC b a hh w h₀ h₁
      simp [hAlt,frontEquiv,frontSwap,active,h₀,h₁]
      linarith only [H]
  · have hAlt : isAlternate a b hh w=false := by
      simp only [isAlternate,decide_eq_false_iff_not]
      exact fun H=>hw (Or.inr H)
    simp [hAlt,frontSwap,hw]

end MultiplicativeConvolutions.BlockedFrontExchange
