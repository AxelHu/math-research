import PrimeObstruction.IntegralTests

/-! # Weights in the direction parameter -/

noncomputable section
namespace PrimeObstruction.Integral

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

lemma scalar_weight (Z : Point p → ι → ZMod p) (hz : ∀ i, Weight p 1 (fun w => Z w i))
    (l : Signed ι) (n : ℕ) : Weight p n (fun w => scalar (Z w) l n) := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => exact Weight.const 1
    | succ n => exact Weight.zero _
  | cons i l ih =>
    rcases i with ⟨i,b⟩
    induction n with
    | zero =>
      simp only [scalar_zero]
      exact Weight.const 1
    | succ n hn =>
      cases b
      · have h := (hz i).mul hn
        rw [Nat.add_comm] at h
        exact (ih (n+1)).sub h
      · have h := (hz i).mul (ih n)
        rw [Nat.add_comm] at h
        exact (ih (n+1)).add h

lemma score_weight (l : Signed ι) (d : ℕ) (V : Point p → ι → ZMod p)
    (hV : ∀ i, Weight p d (fun w => V w i)) :
    Weight p d (fun w => score l (V w)) := by
  induction l with
  | nil => exact Weight.zero _
  | cons i l ih =>
    rcases i with ⟨i,b⟩
    cases b
    · simpa [score] using ((hV i).scale (-1)).add ih
    · exact (hV i).add ih

lemma grad_weight (Z : Point p → ι → ZMod p) (hz : ∀ i, Weight p 1 (fun w => Z w i))
    (l : Signed ι) (V : ι → ZMod p) (n : ℕ) :
    Weight p n (fun w => grad (Z w) l V (n+1)) := by
  simp only [grad]
  apply score_weight
  intro i
  exact (scalar_weight Z hz ((i,false)::l) n).scale (V i)

lemma polar_weight (Z : Point p → ι → ZMod p) (hz : ∀ i, Weight p 1 (fun w => Z w i))
    (l : Signed ι) (U V : ι → ZMod p) (n : ℕ) :
    Weight p n (fun w => polar (n+1) (Z w) U V l) := by
  induction l with
  | nil => exact Weight.zero _
  | cons i l ih =>
    rcases i with ⟨i,b⟩
    cases b
    · exact ih.sub ((grad_weight Z hz ((i,false)::l) V n).scale (U i))
    · exact ih.add ((grad_weight Z hz l V n).scale (U i))

lemma area_weight (Z : Point p → ι → ZMod p) (hz : ∀ i, Weight p 1 (fun w => Z w i))
    (l : Signed ι) (U V : ι → ZMod p) :
    Weight p (p-2) (fun w => area (p-1) (Z w) U V l) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [show p-1 = p-2+1 by omega]
  exact (polar_weight Z hz l U V _).sub (polar_weight Z hz l V U _)

lemma prime_euler (hp : 2 < p) (Z V : ι → ZMod p) (l : Signed ι)
    (he : ∀ n ≤ p-1, scalar Z l n = unitSeries (ZMod p) n) :
    area (p-1) Z Z V l = score l (fun i => V i * (Z i)^(p-1)) := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
  have hev : Even (p-1) := by
    obtain ⟨n,hn⟩ := hodd
    exact ⟨n, by omega⟩
  rw [area_score _ _ _ _ he, Nat.sub_add_cancel (by omega : 1 ≤ p),
    ZMod.natCast_self, zero_mul, sub_zero]
  simp_rw [hev.neg_pow]

end PrimeObstruction.Integral
