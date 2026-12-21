import IrregularPins.RankSelect

/-! A single parent-plane witness is tested again on the genuine posterior at the finer history. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


variable {Ω I V : Type*} [Fintype Ω] {d : ℕ}
  (A : Tubes Ω V d) (Q : Law Ω) (f : ℕ → Ω → I) (i j : ℕ)

def inside (x : Ω) := A.thin i j (A.plane (posterior Q f j x) i j) x

theorem inside_test {x : Ω} (hx : 0 < Q.w x) :
    miss (posterior Q f j x) (inside A Q f i j) ≤ A.β (i+1) := by
  apply le_trans _ (A.witness (posterior Q f j x) i j).le
  apply miss_mono
  intro y hy
  unfold inside posterior
  rw [(Q.in_fibre (f j) hx hy).1]
  exact id

theorem child_test {x : Ω} (hx : 0 < Q.w x)
    (hf : Refines (f j) (f (A.step i+j))) (E : Ω → Prop)
    (hs : ∀ y, E y → inside A Q f i j y)
    (hm : miss (posterior Q f (A.step i+j) x) E < A.β i) :
    rank A Q f i (A.step i+j) x ≤ raised A Q f i j x := by
  apply A.bound _ _ _
  apply lt_of_le_of_lt _ hm
  apply miss_mono
  intro y hy he
  have h := hs y he
  unfold inside posterior at h
  rw [hf _ _ (Q.in_fibre _ hx hy).1] at h
  exact A.child i j _ _ h

theorem avg_miss [Fintype I] (E : Ω → Prop) :
    Q.ev (fun x => miss (posterior Q f j x) E) = miss Q E := by
  have h := Q.ev_conditional (f j) (fun x => mark (¬E x))
  unfold Law.conditional at h
  simpa only [Law.ev_indicator] using h

theorem near_sum [Fintype I] (J : ℕ) :
    (∑ j ∈ range J, miss Q (inside A Q f i j)) ≤ J * A.β (i+1) := by
  have he (j) (_ : j ∈ range J) : miss Q (inside A Q f i j) ≤ A.β (i+1) := by
    rw [←avg_miss Q f j,←Q.ev_const (A.β (i+1))]
    exact Q.ev_mono (fun _ hx => inside_test A Q f i j hx)
  exact (sum_le_sum he).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

end IrregularPins.Persist
