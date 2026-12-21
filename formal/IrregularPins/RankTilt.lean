import IrregularPins.RankCount

/-! All rare events are measured under the original law, with the tilt applied only in the proof. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


variable {Ω I V : Type*} [Fintype Ω] [Fintype I] {d J H L : ℕ}
    (T : Tilt Ω I H) (h : 0 < T.delta)

/-- Lengths increase with i in the paper. Only the three incidence
inclusions in Tubes are needed, so arbitrary lengths are allowed. -/
structure Schedule (T : Tilt Ω I H) (A : Tubes Ω V d)
    (J L : ℕ) (B K u : ℝ) where
  offset : ℕ
  depth : ℕ → ℕ
  D : ℕ → ℝ
  p : ℝ
  ε : ℝ
  Z : Ω → Prop
  length : 0 < L
  trial : J*d ≤ (L:ℝ)*u
  nonneg : 0 ≤ u
  tol : 0 < ε
  stable : K ≤ log (1+ε)*u
  threshold : 0 ≤ p
  end_time : ∀ i < L, offset + J + depth i ≤ H
  short_step : ∀ i < L, A.step i ≤ depth i
  bounded : ∀ i < L, (A.step i:ℝ) * d ≤ u
  decay : ∀ i < L, J*A.β (i+1) ≤ A.β i*u
  start : ∀ i < L, A.β i ≤ 1
  cells : ∀ i < L, Branch (fun j => T.cell (offset+j)) J (depth i) (D i)
  light : ∀ i < L, depth i*K + J*(D i*p) ≤ log 2 * (A.β (i+1)*u/2)
  noise : ∀ i < L, J*(exp K*T.μ.mass Z) ≤ A.β (i+1)*u/2

namespace Schedule

variable {T} {A : Tubes Ω V d} {B K u : ℝ} (S : Schedule T A J L B K u)

def history (j : ℕ) := T.cell (S.offset+j)
def good (j : ℕ) := T.stable S.ε (S.offset+j)
def lost (i j : ℕ) (x : Ω) :=
  S.Z x ∨ short T.μ S.history (S.depth i) S.p j x

theorem nested {k : ℕ} (hk : S.offset + k ≤ H) : Nested S.history k :=
  fun _ _ ha hb => T.nested _ _ (Nat.add_le_add_left ha _)
    ((Nat.add_le_add_left hb _).trans hk)

theorem unstable (ht : ∀ x, T.A H x ≤ B) (hc : log (B/T.delta) ≤ K) :
    (T.law h).tally J (fun j x => ¬S.good j x) ≤ u := by
  let c j := (T.law h).mass (T.unstable S.ε j)
  have ht' : S.offset + J ≤ H := by
    have := S.end_time 0 S.length
    omega
  have hh : (∑ j ∈ range (S.offset+J), c j) ≤ ∑ j ∈ range H, c j :=
    sum_le_sum_of_subset_of_nonneg (range_mono ht') (fun _ _ _ => Law.mass_nonneg _ _)
  rw [sum_range_add] at hh
  have hl := (le_add_of_nonneg_left (sum_nonneg (s:=range S.offset)
    (f:=c) (fun _ _ => Law.mass_nonneg _ _))).trans hh
  exact hl.trans ((T.instability_sum h ht S.tol).trans
    ((div_le_iff₀ (log_pos (show 1 < 1+S.ε by linarith only [S.tol]))).mpr
      ((hc.trans S.stable).trans_eq (mul_comm _ _))))

theorem rare (hb : 0 < B) (ht : ∀ x, T.A H x ≤ B) (hc : log (B/T.delta) ≤ K)
    {i : ℕ} (hi : i < L) :
    (T.law h).tally J (S.lost i) ≤ A.β (i+1)*u ∧ J*(T.law h).mass S.Z ≤ u := by
  have hr := (log_le_log_iff (div_pos hb h) (exp_pos K)).mp ((log_exp K).symm ▸ hc)
  have tr := of_tilt T h hb ht S.tol hc hr
  have hn := S.nested (k:=J+S.depth i) (by rw [←add_assoc];exact S.end_time i hi)
  have he := rare_window (T.law h) T.μ S.history tr.ac hn (S.cells i hi) S.threshold
  have hl := le_of_mul_le_mul_left
    (he.trans ((add_le_add (mul_le_mul_of_nonneg_left tr.cost (Nat.cast_nonneg _))
      le_rfl).trans (S.light i hi))) (log_pos (by norm_num : (1:ℝ) < 2))
  have hz := (mul_le_mul_of_nonneg_left (tr.bound S.Z) (Nat.cast_nonneg J)).trans (S.noise i hi)
  constructor
  · apply (combine (T.law h) J (fun _ => S.Z)
      (short T.μ S.history (S.depth i) S.p)).trans
    rw [show (T.law h).tally J (fun _ => S.Z) = J*(T.law h).mass S.Z by
      rw [Law.tally,sum_const,card_range,nsmul_eq_mul]]
    linarith only [hz,hl]
  · linarith only [hz,mul_le_of_le_one_left S.nonneg ((A.dec i).trans (S.start i hi)),S.nonneg]

end Schedule

end IrregularPins.Persist
