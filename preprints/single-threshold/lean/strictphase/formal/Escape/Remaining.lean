import RowWalk.Average

/-! # Late crossings, remaining maxima and negative mean -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section Ever

variable {L S : Type*} [Fintype L] {P : Chain S L} {f : S → ℝ}
    {z : ℝ} {m k : ℕ}

/-- Probability of reaching z at any time from zero to m, including both ends. -/
def ever (P : Chain S L) (f : S → ℝ) (z : ℝ) : ℕ → S → ℝ
  | 0, s => if z ≤ f s then 1 else 0
  | m+1,s => if z ≤ f s then 1 else P.step (ever P f z m) s

theorem ever_one (P : Chain S L) (m : ℕ) {s : S} (h : z ≤ f s) :
    ever P f z m s = 1 := by
  cases m <;> simp only [ever,if_pos h]

theorem ever_nn (P : Chain S L) (f : S → ℝ) (z : ℝ) (m : ℕ) (s : S) :
    0 ≤ ever P f z m s := by
  induction m generalizing s with
  | zero => simp only [ever]; split <;> simp
  | succ m ih =>
    rw [ever]
    split
    · exact zero_le_one
    · exact (P.step_const 0 s).symm.le.trans (P.step_mono fun _ ↦ ih _)

theorem ever_le (P : Chain S L) (f : S → ℝ) (z : ℝ) (m : ℕ) (s : S) :
    ever P f z m s ≤ 1 := by
  induction m generalizing s with
  | zero => simp only [ever]; split <;> simp
  | succ m ih =>
    rw [ever]
    split
    · exact le_rfl
    · exact (P.step_mono (g := fun _ ↦ 1) (fun _ ↦ ih _)).trans_eq (P.step_const 1 s)

theorem ever_harmonic {H : S → ℝ} (hn : ∀ s, 0 ≤ H s) (hh : ∀ s, P.step H s = H s)
    (hf : ∀ s, z ≤ f s → 1 ≤ H s) (m : ℕ) (s : S) :
    ever P f z m s ≤ H s := by
  induction m generalizing s with
  | zero =>
    rw [ever]
    split
    · exact hf _ ‹_›
    · exact hn s
  | succ m ih =>
    rw [ever]
    split
    · exact hf _ ‹_›
    · exact (P.step_mono (g := H) (fun _ ↦ ih _)).trans_eq (hh s)

def later (P : Chain S L) (f : S → ℝ) (z : ℝ) (k m : ℕ) :=
  P.atTime (ever P f z m) k

lemma later_le (P : Chain S L) (f : S → ℝ) (z : ℝ) (k m : ℕ) (s : S) :
    later P f z k m s ≤ 1 :=
  (monotone_time P (ever_le P f z m) k s).trans_eq (P.time_const 1 k s)

lemma later_inside (P : Chain S L) (f : S → ℝ) (z : ℝ) (k m : ℕ) (s : S) :
    later P f z k m s ≤ ever P f z (k+m) s := by
  induction k generalizing s with
  | zero => rw [later,Chain.time_zero,zero_add]
  | succ k ih =>
    rw [Nat.succ_add,ever]
    split
    · exact later_le P _ _ _ _ _
    · exact P.step_mono fun i ↦ ih _

lemma later_add (P : Chain S L) (f : S → ℝ) (z : ℝ) (k j m : ℕ) :
    later P f z (k+j) m = P.atTime (later P f z j m) k :=
  add_time _ _ _ _

end Ever

section Record

variable {L S : Type*} [Fintype L] {P : Chain S L} {f : S → ℝ}
    {z : ℝ} {m k : ℕ}

/-- Expected maximum up to time m with a fixed lower floor. -/
def record (P : Chain S L) (f : S → ℝ) : ℕ → ℝ → S → ℝ
  | 0, u, s => max u (f s)
  | m+1, u, s => P.step (record P f m (max u (f s))) s

def recordValue (P : Chain S L) (f : S → ℝ) (m : ℕ) (s : S) := record P f m (f s) s

lemma record_mono (P : Chain S L) (f : S → ℝ) (m : ℕ) {u v : ℝ} (h : u ≤ v) (s : S) :
    record P f m u s ≤ record P f m v s := by
  induction m generalizing u v s with
  | zero => exact max_le_max h le_rfl
  | succ m ih => exact P.step_mono fun _ ↦ ih (max_le_max h le_rfl) _

lemma recordValue_eq (P : Chain S L) (f : S → ℝ) (m : ℕ) {u : ℝ} {s : S}
    (h : u ≤ f s) : recordValue P f m s = record P f m u s := by
  cases m <;> simp only [recordValue,record,max_eq_right h,max_self]

lemma record_floor (P : Chain S L) (f : S → ℝ) (m : ℕ) (u : ℝ) (s : S) :
    recordValue P f m s ≤ record P f m u s := by
  rcases le_total u (f s) with hv|hv
  · exact (recordValue_eq P f m hv).le
  · exact record_mono P f m hv s

theorem record_gap (P : Chain S L) (f : S → ℝ) (m : ℕ) {u z : ℝ}
    (hu : u ≤ z) (s : S) :
    record P f m u s + 1 - ever P f z m s ≤ record P f m (z+1) s := by
  induction m generalizing u s with
  | zero =>
    rw [ever,record,record]
    split
    · rw [add_sub_cancel_right]
      exact max_le_max (by linarith) le_rfl
    · rw [sub_zero]
      exact (add_le_add (max_le hu (by linarith : f s ≤ z)) (le_refl 1)).trans
        (le_max_left _ _)
  | succ m ih =>
    by_cases h : z ≤ f s
    · rw [ever_one P _ h,add_sub_cancel_right]
      exact record_mono _ _ _ (by linarith) _
    have hf := (not_le.mp h).le
    have h₁ := P.step_mono (s := s)
      (f := fun x ↦ record P f m (max u (f s)) x + 1 - ever P f z m x)
      (g := record P f m (z+1)) (fun _ ↦ ih (max_le hu hf) _)
    rw [Chain.step_sub,Chain.step_add,Chain.step_const] at h₁
    rw [record,record,ever,if_neg h,max_eq_left (by linarith : f s ≤ z+1)]
    exact h₁

lemma record_extra (P : Chain S L) (f : S → ℝ) (m : ℕ) (z : ℝ) (s : S) :
    recordValue P f m s + 1 - ever P f z m s ≤ record P f m (z+1) s :=
  (sub_le_sub_right (add_le_add (record_floor P f m z s) le_rfl) _).trans
    (record_gap _ _ _ le_rfl _)

lemma record_extend (P : Chain S L) (f : S → ℝ) (k m : ℕ) (z : ℝ) (s : S) :
    P.atTime (record P f m z) k s ≤ record P f (k+m) z s := by
  induction k generalizing s with
  | zero => rw [zero_add,Chain.time_zero]
  | succ k ih =>
    rw [Nat.succ_add,record,Chain.time_succ]
    exact P.step_mono fun i ↦ (ih (P.move s i)).trans
      (record_mono _ _ _ (le_max_left _ _) _)

theorem record_drop (P : Chain S L) (f : S → ℝ) (k m : ℕ) (s : S) :
    P.atTime (recordValue P f m) k s + 1 - later P f (f s - 1) k m s ≤
      recordValue P f (k+m) s := by
  have he := monotone_time P (record_extra P f m (f s - 1)) k s
  simp only [Chain.time_sub,Chain.time_add,Chain.time_const,sub_add_cancel] at he
  exact he.trans (record_extend _ _ _ _ _ _)

end Record

section RecordCost

variable {L S : Type*} [Fintype L] {P : Chain S L} {f : S → ℝ}
    {z : ℝ} {m k : ℕ}
    {A C u : ℝ}

lemma record_crude (rise : ∀ s i, f (P.move s i) ≤ f s + C) (hc : 0 ≤ C)
    (m : ℕ) (s : S) (hu : u ≤ A) (hf : f s + m*C ≤ A) :
    record P f m u s ≤ A := by
  induction m generalizing u s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hf
    exact max_le hu hf
  | succ m ih =>
    push_cast at hf
    rw [record]
    refine le_trans ?_ (P.step_const A s).le
    refine P.step_mono fun i ↦ ih _ (max_le hu ?_) ?_
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hc]
    · linarith [rise s i]

theorem record_risk (rise : ∀ s i, f (P.move s i) ≤ f s + C) (hc : 0 ≤ C)
    (ha : 0 ≤ A) (m : ℕ) (s : S) (hu : u ≤ z) (hf : f s + m*C ≤ z+A) :
    record P f m u s ≤ z + A * ever P f z m s := by
  induction m generalizing s u with
  | zero =>
    rw [record,ever]
    split
    · rw [mul_one]
      simp only [Nat.cast_zero,zero_mul,add_zero] at hf
      exact max_le (hu.trans (le_add_of_nonneg_right ha)) hf
    · rw [mul_zero,add_zero]
      exact max_le hu (by linarith)
  | succ m ih =>
    by_cases hh : z ≤ f s
    · rw [ever_one P _ hh,mul_one]
      exact record_crude rise hc _ _ (hu.trans (le_add_of_nonneg_right ha)) hf
    push_cast at hf
    rw [record,ever,if_neg hh]
    have hs := P.step_mono (s := s)
      (f := record P f m (max u (f s))) (g := fun t ↦ z + A * ever P f z m t)
      (fun i ↦ ih _ (max_le hu (not_le.mp hh).le) (by linarith [rise s i]))
    rw [Chain.step_add,Chain.step_const,Chain.step_smul] at hs
    exact hs

theorem record_descent (late : ∀ s m, later P f (f s - 1) k m s ≤ 1/2)
    (n : ℕ) (s : S) :
    P.atTime f (n*k) s + n*(1/2:ℝ) ≤ recordValue P f (n*k) s := by
  induction n generalizing s with
  | zero => simp only [Nat.cast_zero,zero_mul,add_zero,recordValue,record,
      Chain.time_zero,max_self,le_refl]
  | succ n ih =>
    have hh := monotone_time P (f := fun t ↦ P.atTime f (n*k) t + n*(1/2:ℝ))
      (g := recordValue P f (n*k)) ih k s
    simp only [Chain.time_add,Chain.time_const] at hh
    rw [Nat.succ_mul,Nat.add_comm _ k,add_time P f]
    push_cast
    linarith [record_drop P f k (n*k) s,late s (n*k)]

/-- The exceptional probability in the maximum estimate may be chosen
after k is fixed.  There is no prescribed rate of decay in the height. -/
theorem negative (late : ∀ s m, later P f (f s - 1) k m s ≤ 1/2)
    (rise : ∀ s i, f (P.move s i) ≤ f s + C) (hc : 0 ≤ C)
    (s : S) (hz : f s ≤ z) (n : ℕ) {ε : ℝ}
    (risk : ever P f z (n*k) s ≤ ε) (cheap : (k:ℝ)*C*ε ≤ 1/4) :
    P.atTime f (n*k) s ≤ z - n/4 := by
  have hnn : 0 ≤ ((n*k:ℕ):ℝ)*C := mul_nonneg (Nat.cast_nonneg _) hc
  have hm := record_risk rise hc hnn (n*k) s hz (add_le_add hz le_rfl)
  have hb := (record_descent late n s).trans (hm.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left risk hnn)))
  have h₁ := mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg (α := ℝ) n)
  push_cast at hb
  linarith

end RecordCost

end Escape
end
