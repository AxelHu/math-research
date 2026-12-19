import MovingExceptions.GeneratorWeights

/-! The maximum number of parameters is achieved either by a linear
generator or by one of top degree. The statement also covers the small
base spaces, where the raw summand need not be convex. -/
namespace MovingExceptions.Generator
open Finset

theorem ends (f : ℕ → ℕ) {D e : ℕ} (he : 1 ≤ e) (hd : e ≤ D)
    (h : ∀ m, m+3 ≤ D → 2*f (m+2) ≤ f (m+1) + f (m+3)) :
    f e ≤ max (f 1) (f D) := by
  have lower (m) (hm : m+2 ≤ D) (hfall : f (m+2) < f (m+1)) : f (m+1) ≤ f 1 := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hx := h m (by omega)
      simp only [Nat.add_assoc,Nat.reduceAdd] at hfall
      have h' : f (m+2) < f (m+1) := by omega
      exact h'.le.trans (ih (by omega) h')
  induction D with
  | zero => omega
  | succ d ih =>
    by_cases eq : e = d+1
    · subst e
      exact le_max_right _ _
    have hl := ih (by omega) (fun m hm => h m (by omega)) (fun m hm hx => lower m (by omega) hx)
    apply hl.trans
    apply max_le (le_max_left _ _)
    rcases le_or_gt (f d) (f (d+1)) with hu|hu
    · exact hu.trans (le_max_right _ _)
    cases d with
    | zero => omega
    | succ n => exact (lower n le_rfl hu).trans (le_max_left _ _)

def major (b D e : ℕ) : ℕ :=
  match b with
  | 0 => 1
  | 1 => D+2-e
  | n+2 => width (n+2) D e

theorem width_major (b : ℕ) {D e : ℕ} (he : 0 < e) (hd : e ≤ D) :
    width b D e ≤ major b D e := by
  match b with
  | 0 => exact width_none D e he
  | 1 => exact width_one he hd
  | _+2 => exact le_rfl

theorem major_linear (b D : ℕ) : major b D 1 = Nat.multichoose (b+1) D := by
  match b with
  | 0 => simp [major]
  | 1 => simp [major,Nat.multichoose_two]
  | _+2 => exact width_linear _ _

theorem major_top (b D : ℕ) (h : 0 < D) : major b D D = Nat.multichoose b D + 1 := by
  match b with
  | 0 =>
    cases D with
    | zero => omega
    | succ d => simp [major]
  | 1 => simp [major]
  | _+2 => exact width_top _ _ h

theorem major_convex (b D m : ℕ) (h : m+3 ≤ D) :
    2*major b D (m+2) ≤ major b D (m+1) + major b D (m+3) := by
  match b with
  | 0 => norm_num [major]
  | 1 => simp only [major]; omega
  | n+2 => exact width_convex n D m

theorem generator_ends (b v k : ℕ) {e D : ℕ} (he : 1 ≤ e) (hd : e ≤ D) :
    loss b v e + k * width b D e ≤
      max (v + k * Nat.multichoose (b+1) D) (loss b v D + k * (Nat.multichoose b D + 1)) := by
  let f := fun a => loss b v a + k * major b D a
  have hc (m) (hm : m+3 ≤ D) : 2*f (m+2) ≤ f (m+1) + f (m+3) := by
    have hx := loss_convex b v m
    have hy := Nat.mul_le_mul_left k (major_convex b D m hm)
    unfold f
    linarith
  have ha := ends f he hd hc
  have hb : loss b v 1 = v := by simp [loss]
  unfold f at ha
  rw [hb,major_linear,major_top _ _ (by omega)] at ha
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left k (width_major b he hd)) _).trans ha

end MovingExceptions.Generator
