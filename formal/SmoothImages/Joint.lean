import SmoothImages.Labels

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

variable {Ω : Type*} [Fintype Ω] [DecidableEq ι]

omit [Fintype ι] in
theorem piece_nonneg {p : Ω → ℝ} (hp : ∀ x, 0 < p x) (S : Ω → ι)
    (F : Ω → ℝ) (hF : ∀ x, 0 ≤ F x) (i : ι) :
    0 ≤ piece p S F i := by
  unfold piece av
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (hp x).le (by dsimp only; split <;> simp [hF x])

omit [Fintype ι] in
theorem piece_le {p : Ω → ℝ} (hp : ∀ x, 0 < p x) (S : Ω → ι)
    (F : Ω → ℝ) (hF : ∀ x, 0 ≤ F x) (i : ι) :
    piece p S F i ≤ av p F := by
  apply av_le hp
  intro x
  split
  · exact le_rfl
  · exact hF x

variable {p : Ω → ℝ} {n : ℕ}

def newLabel (S : (Fin n → Ω) → ι) (k : Fin n) (x : Fin n → Ω) (b : Ω) : ι :=
  S (Function.update x k b)

/-- Joint mass of the original label and its one-coordinate resampling. -/
def joint (p : Ω → ℝ) (S : (Fin n → Ω) → ι) (k : Fin n) (i j : ι) : ℝ :=
  piece (productWeight p n) S (fun x => masses p (newLabel S k x) j) i

omit [Fintype ι] in
theorem joint_nonneg (hp : ∀ b, 0 < p b) (S : (Fin n → Ω) → ι)
    (k : Fin n) (i j : ι) : 0 ≤ joint p S k i j :=
  piece_nonneg (productWeight_pos hp n) S _
    (fun x => piece_nonneg hp (newLabel S k x) (fun _ => 1) (fun _ => zero_le_one) j) i

omit [Fintype ι] in
theorem joint_le (hp : ∀ b, 0 < p b) (hs : ∑ b, p b = 1) (S : (Fin n → Ω) → ι)
    (k : Fin n) (i j : ι) : joint p S k i j ≤ masses (productWeight p n) S j := by
  refine (piece_le (productWeight_pos hp n) S _
    (fun x => piece_nonneg hp (newLabel S k x) (fun _ => 1) (fun _ => zero_le_one) j) i).trans_eq ?_
  exact refresh hs n k (fun x => if S x = j then (1 : ℝ) else 0)

/-- A row of the joint law determines the conditional replacement charge. -/
theorem charge_row (p : Ω → ℝ) (S : (Fin n → Ω) → ι)
    (k : Fin n) (i : ι) (L : ℝ) :
    piece (productWeight p n) S (infoCharge p S L k) i =
      ∑ j, joint p S k i j * upward L (centered (masses (productWeight p n) S) i)
        (centered (masses (productWeight p n) S) j) := by
  let outmass := masses (productWeight p n) S
  let F (j : ι) := upward L (centered outmass i) (centered outmass j)
  have he (x : Fin n → Ω) :
      (if S x = i then infoCharge p S L k x else 0) =
        ∑ j, (if S x = i then masses p (newLabel S k x) j else 0) * F j := by
    split_ifs with h
    · dsimp only [infoCharge, charge]
      rw [h]
      exact (av_masses p (newLabel S k x) F).symm
    · simp
  unfold piece
  simp_rw [he]
  rw [av_sum]
  exact Finset.sum_congr rfl fun _ _ => av_mul _ _ _

end SmoothImages
