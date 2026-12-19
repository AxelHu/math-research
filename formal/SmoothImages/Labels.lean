import SmoothImages.Charges

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

variable {Ω : Type*} [Fintype Ω] [DecidableEq ι]

/-- Integral over the fiber of a finite reading. -/
def piece (p : Ω → ℝ) (S : Ω → ι) (F : Ω → ℝ) (i : ι) : ℝ :=
  av p (fun x => if S x = i then F x else 0)

def masses (p : Ω → ℝ) (S : Ω → ι) : ι → ℝ := piece p S (fun _ => 1)

theorem group_pieces (p : Ω → ℝ) (S : Ω → ι) (Y : ι → ℝ) (F : Ω → ℝ) :
    av p (fun x => Y (S x) * F x) = ∑ i, Y i * piece p S F i := by
  simp only [av, piece, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem av_masses (p : Ω → ℝ) (S : Ω → ι) (Y : ι → ℝ) :
    av (masses p S) Y = av p (fun x => Y (S x)) := by
  have h := group_pieces p S Y (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem masses_sum {p : Ω → ℝ} (hs : ∑ x, p x = 1) (S : Ω → ι) :
    ∑ i, masses p S i = 1 := by
  simpa only [av, mul_one, hs] using av_masses p S (fun _ => 1)

theorem functional_masses (p : Ω → ℝ) (S : Ω → ι) (Y : ι → ℝ) :
    functional (masses p S) Y = functional p (fun x => Y (S x)) := by
  simp only [functional_av, av_masses]

theorem piece_bound (p : Ω → ℝ) (S : Ω → ι) (Y : ι → ℝ) (F : Ω → ℝ)
    (C : ℝ) (hy : ∀ i, 0 ≤ Y i) (hf : ∀ i, piece p S F i ≤ C * masses p S i) :
    av p (fun x => Y (S x) * F x) ≤ C * av (masses p S) Y := by
  rw [group_pieces, av, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (hf i) (hy i)).trans_eq (by ring)

variable {p : Ω → ℝ} {n : ℕ} {L C V : ℝ}

/-- Charges are evaluated using the information of the output label. -/
def infoCharge (p : Ω → ℝ) (S : (Fin n → Ω) → ι) (L : ℝ) (k : Fin n) :=
  charge p (fun x => centered (masses (productWeight p n) S) (S x)) L k

/-- Uniform conditional bounds and the range of the information imply
the full real-parameter concentration theorem for a labeled product. -/
theorem label_concentration (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (S : (Fin n → Ω) → ι) (hm : ∀ i, 0 < masses (productWeight p n) S i)
    (hV : 0 ≤ V) (hC : ↑n * C ≤ V)
    (hb : ∀ i, |centered (masses (productWeight p n) S) i| ≤ V * L)
    (hh : ∀ k i, piece (productWeight p n) S (infoCharge p S L k) i ≤
      C * masses (productWeight p n) S i) :
    Concentrated (masses (productWeight p n) S) V := by
  apply concentrated_of_entropy hm (masses_sum (productWeight_sum hs n) S) hV hb
  intro t ht
  let r := productWeight p n
  let b := masses r S
  let X := fun x => centered b (S x)
  let Y := fun i => exp (t * centered b i)
  have h := tensor_charge hp hs X ht
  rw [functional_masses]
  refine h.trans ?_
  have hsum : av r (fun x => exp (t * X x) * ∑ k, charge p X L k x) ≤
      V * moment b t := by
    calc
      _ = ∑ k, av r (fun x => Y (S x) * infoCharge p S L k x) := by
        simp only [Finset.mul_sum, av_sum]
        rfl
      _ ≤ ∑ _k : Fin n, C * av b Y := Finset.sum_le_sum fun k _ =>
        piece_bound r S Y _ C (fun i => (exp_pos _).le) (hh k)
      _ = (↑n * C) * moment b t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hC
        (zero_le_one.trans (moment_ge_one hm (masses_sum (productWeight_sum hs n) S) t))
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg t)).trans_eq (by
    change t ^ 2 * (V * moment b t) = V * t ^ 2 * moment b t
    ring)

end SmoothImages
