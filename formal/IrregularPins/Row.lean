import IrregularPins.Charts
import IrregularPins.Radial

/-! A residue of block times indexed in reverse spatial order. No independence between the two histories is used. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω F I A B : Type*} [Fintype Ω] [Fintype F] [Fintype I] [Fintype A] [Fintype B]

theorem cut_sum (z : ℕ → ℝ) {u J : ℕ} (h : u ≤ J) :
    (∑ i ∈ range J, if i < u then z i else 0) = ∑ i ∈ range u, z i := by
  have he : (range J).filter (fun i => i < u) = range u := by
    ext i
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun hi => hi.trans_le h
  rw [← sum_filter,he]

/-- With i increasing, the spatial labels coarsen and the pin histories
refine. The fixed f is the source with its noise, held throughout the chain. -/
structure Row (Q : Law Ω) (J : ℕ) (p l C : ℝ) (f : Ω → F)
    (X : ℕ → Ω → I) (Y : ℕ → Ω → A) (V : ℕ → Ω → B)
    (S T bad : ℕ → Ω → Prop) : Prop where
  spatial : ∀ i < J, Refines (X (i+1)) (X i)
  angular : ∀ i < J, Refines (Y i) (Y (i+1))
  pin : ∀ i < J, Refines (V i) (V (i+1))
  chart : ∀ i < J, Chart Q (X (i+1)) (X i) (history f (Y i) (V i))
    (Y (i+1)) (history f (Y (i+1)) (V (i+1))) (S i) (T i) (bad i) p l C

def joint (f : Ω → F) (Y : ℕ → Ω → A) (V : ℕ → Ω → B) (i : ℕ) :=
  history f (Y i) (V i)
def fee (Q : Law Ω) (f : Ω → F) (Y : ℕ → Ω → A) (V : ℕ → Ω → B) (i : ℕ) :=
  radial Q f (Y i) (V i) (Y (i+1)) (V (i+1))

variable {Q : Law Ω} {J : ℕ} {p l C : ℝ} {f : Ω → F} {X : ℕ → Ω → I}
  {Y : ℕ → Ω → A} {V : ℕ → Ω → B} {S T bad : ℕ → Ω → Prop}

theorem Row.paid (D : Row Q J p l C f X Y V S T bad)
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hc : 0 ≤ C) (u : ℕ) (i : ℕ) (hi : i < J) :
    increase Q (X (i+1)) (X i) + weight p * increase Q (joint f Y V i) (joint f Y V (i+1)) +
      (if i < u then (1-weight p)*increase Q (joint f Y V i) (joint f Y V (i+1)) else 0) ≤
    toll Q (S i) (T i) (bad i) p l C + (if i < u then fee Q f Y V i else 0) := by
  obtain ⟨h₀,h₁⟩ := (D.chart i hi).bounds hp hl hc
  rw [givenH_eq Q (D.spatial i hi)] at h₀ h₁
  have hh : Refines (history f (Y i) (V i)) (history f (Y (i+1)) (V (i+1))) :=
    bundle_ref (bundle_ref (self_ref _) (D.angular i hi)) (D.pin i hi)
  rw [givenH_eq Q hh] at h₀
  by_cases h : i < u
  · rw [if_pos h,if_pos h,joint,joint,fee,split_step Q (D.angular i hi) (D.pin i hi)]
    linarith only [h₁]
  · simpa only [if_neg h,add_zero,joint] using h₀

omit [Fintype I] in
theorem reversed_sum (Q : Law Ω) (X : ℕ → Ω → I) (J : ℕ) :
    (∑ i ∈ range J, increase Q (X (i+1)) (X i)) = increase Q (X J) (X 0) := by
  have h : ∀ i ∈ range J, increase Q (X (i+1)) (X i) = -increase Q (X i) (X (i+1)) :=
    fun i _ => (neg_sub _ _).symm
  rw [sum_congr rfl h,sum_neg_distrib,increase_sum,increase,increase,neg_sub]

def rowCost (Q : Law Ω) (J : ℕ) (p l C : ℝ) (S T bad : ℕ → Ω → Prop) :=
  ∑ i ∈ range J, toll Q (S i) (T i) (bad i) p l C

theorem Row.telescope (D : Row Q J p l C f X Y V S T bad)
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hc : 0 ≤ C) {u : ℕ} (hu : u ≤ J) :
    increase Q (X J) (X 0) +
      weight p * increase Q (joint f Y V 0) (joint f Y V J) +
      (1-weight p) * increase Q (joint f Y V 0) (joint f Y V u) ≤
    rowCost Q J p l C S T bad + ∑ i ∈ range u, fee Q f Y V i := by
  have he := sum_le_sum (s:=range J) (fun i hi => D.paid hp hl hc u i (mem_range.mp hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,reversed_sum,
    ← mul_sum,increase_sum,cut_sum _ hu,cut_sum _ hu,← mul_sum,increase_sum] at he
  exact he

end IrregularPins
