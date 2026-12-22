import CutOverlaps.HistoryReturns

/-! Padded letters. Only the selected real components of the domain
are assumed invariant. A fixed, sufficiently long innermost linear
word sends the entire real slice into the component at zero. Thus
the padded alphabet satisfies the global reality hypothesis for
generating the Lie algebra. Its words are still original words. -/

noncomputable section
open Set Metric Filter Topology Function HolomorphicOverlaps AnalyticOverlaps.Field
namespace CutOverlaps.Curve

structure Padding {A : Type*} (U : Set ℂ) (f : A → ℂ → ℂ) where
  op : IsOpen U
  conn : IsPreconnected U
  zero : 0 ∈ U
  bounded : Bornology.IsBounded U
  letters : ∀ i, Regular U (f i)
  ref : A
  a : ℝ
  size : 0 < |a| ∧ |a| < 1
  linear : ∀ z ∈ U, f ref z = (a:ℂ)*z
  moved : ∃ i, f i 0 ≠ 0
  κ : ℝ
  pos : 0 < κ
  lower : ∀ i, LowerOn U (f i) κ
  n : ℕ
  real : ∀ w : List A, RealOn U (word f (List.replicate n ref ++ w))

namespace Padding
variable {A : Type*} {U : Set ℂ} {f : A → ℂ → ℂ} (t : Padding U f)

def pad (w : List A) := List.replicate t.n t.ref ++ w

def letter (i : A) := word f (t.pad [i])

def spread (w : List A) := w.flatMap (fun i => t.pad [i])

theorem bound (w : List A) : LowerOn U (word f w) (t.κ ^ w.length) := by
  induction w with
  | nil => intro z _ y _; simp [word]
  | cons i w ih =>
    intro z hz y hy
    rw [List.length_cons,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (t.lower i z hz y hy)
      (pow_nonneg t.pos.le _)).trans (ih _ ((t.letters i).maps hz) _ ((t.letters i).maps hy))

theorem branch (w : List A) : Branch U (word f (t.pad w)) := by
  have h := Regular.words t.letters (t.pad w)
  exact ⟨h.analytic,h.maps,h.noncritical,t.real w⟩

theorem padded (i : A) : Branch U (t.letter i) := t.branch [i]

theorem base : Branch U (f t.ref) := by
  have h := t.letters t.ref
  refine ⟨h.analytic,h.maps,h.noncritical,?_⟩
  intro x hx
  rw [t.linear _ hx,←Complex.ofReal_mul,Complex.ofReal_im]

theorem pad_length (w : List A) : (t.pad w).length = t.n + w.length := by
  simp [pad]

theorem spread_length (w : List A) : (t.spread w).length = (t.n+1)*w.length := by
  induction w with
  | nil => simp [spread]
  | cons i w ih =>
    simp only [spread,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    rw [pad_length,add_comm]
    exact congrArg (· + (t.n+1)) ih

theorem spread_word (w : List A) : word f (t.spread w) = word t.letter w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change word f (t.pad [i] ++ t.spread w) = _
    rw [word_append,ih]
    rfl

theorem value (w : List A) {z : ℂ} (hz : z ∈ U) :
    word f (t.pad w) z = word f w ((t.a:ℂ)^t.n * z) := by
  rw [pad,word_append,comp_apply,word_linear t.base t.linear _ hz]

theorem inner {z : ℂ} (hz : z ∈ U) : ((t.a:ℂ)^t.n * z) ∈ U := by
  rw [←word_linear t.base t.linear _ hz]
  exact (Regular.words t.letters _).maps hz

theorem scale {z : ℂ} (hz : z ∈ U) :
    t.letter t.ref z = ((t.a ^ (t.n+1) : ℝ):ℂ)*z := by
  rw [letter,t.value _ hz]
  change f t.ref _ = _
  rw [t.linear _ (t.inner hz),Complex.ofReal_pow,pow_succ',mul_assoc]

theorem shrink : 0 < |t.a ^ (t.n+1)| ∧ |t.a ^ (t.n+1)| < 1 := by
  rw [abs_pow]
  exact ⟨pow_pos t.size.1 _,pow_lt_one₀ t.size.1.le t.size.2 (Nat.succ_ne_zero _)⟩

theorem separate : ∃ j, t.letter t.ref 0 ≠ t.letter j 0 := by
  obtain ⟨j,hj⟩ := t.moved
  refine ⟨j,?_⟩
  rw [t.scale t.zero,letter,t.value _ t.zero,mul_zero,mul_zero]
  exact hj.symm

end Padding
end CutOverlaps.Curve