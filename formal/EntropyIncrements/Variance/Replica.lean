import EntropyIncrements.Variance.Traces

/-!
# A two-copy description of a projection

For an independent sum, retain the coordinates of one block in the
first copy and resample the other coordinates from a second copy.
The covariance with this replica is the conditional-mean variance.
We use this description with both finite and countable alphabets.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

namespace Law

variable {α : Type*} (P : Law α) (R : α × α → α)

/-- For a coordinate exchange the unused copy has mass at most one. -/
def Admissible : Prop := ∀ z, P.copies.p z ≤ P.p (R z)

def cross (f : α → ℝ) (z : α × α) := f z.1 * f (R z)

def projected (f : α → ℝ) := P.copies.mean (cross R f) - P.mean f ^ 2

def finiteProjected (S : Exhaustion α) (n : ℕ) (f : α → ℝ) :=
  P.copies.cut S.copies n (cross R f) - P.cut S n f ^ 2

theorem first_le (z : α × α) : P.copies.p z ≤ P.p z.1 :=
  mul_le_of_le_one_right (P.pos _).le (P.le_one _)

theorem cross_cap {f : α → ℝ} {b : ℝ} (hr : P.Admissible R)
    {z : α × α} (h₁ : f z.1 ^ 2 ≤ P.cap b z.1)
    (h₂ : f (R z) ^ 2 ≤ P.cap b (R z)) :
    |cross R f z| ≤ P.copies.cap b z := by
  rw [cross,abs_mul]
  nlinarith only [h₁.trans (P.cap_le (P.first_le z)), h₂.trans (P.cap_le (hr z)),
    sq_nonneg (|f z.1|-|f (R z)|),sq_abs (f z.1),sq_abs (f (R z))]

variable {f : α → ℝ} {F : ℕ → α → ℝ} {b : ℝ}
  (ht : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (f i)))

include ht in
theorem second_limit (hf : ∀ n i, F n i ^ 2 ≤ P.cap b i) :
    Tendsto (fun n => P.second (F n)) atTop (𝓝 (P.second f)) := by
  refine P.mean_limit (b := b) (fun i => (ht i).pow 2) (fun n i => ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hf n i

include ht in
theorem variance_limit (hf : ∀ n i, F n i ^ 2 ≤ P.cap b i) :
    Tendsto (fun n => P.variance (F n)) atTop (𝓝 (P.variance f)) :=
  (P.second_limit ht hf).sub ((P.mean_limit ht (fun n => P.abs_le_cap (hf n))).pow 2)

include ht in
theorem projected_limit (hr : P.Admissible R) (hf : ∀ n i, F n i ^ 2 ≤ P.cap b i) :
    Tendsto (fun n => P.projected R (F n)) atTop (𝓝 (P.projected R f)) :=
  (P.copies.mean_limit (F := fun n => cross R (F n)) (f := cross R f)
    (fun i => (ht i.1).mul (ht (R i)))
    (fun n _ => P.cross_cap R hr (hf n _) (hf n _))).sub
      ((P.mean_limit ht (fun n => P.abs_le_cap (hf n))).pow 2)

variable (S : Exhaustion α) (hb : 0 ≤ b)
  (hF : ∀ n i, i ∈ S.cells n → F n i ^ 2 ≤ P.cap b i)

include ht hb hF

theorem cut_first :
    Tendsto (fun n => P.cut S n (F n)) atTop (𝓝 (P.mean f)) := by
  refine P.limit_cut S (b := b+1) (by linarith) ht (fun n i hi => ?_)
  have ha := hF n i hi
  unfold cap at *
  nlinarith only [ha,sq_nonneg (|F n i|-1),sq_abs (F n i),sq_nonneg (F n i)]

theorem cut_second :
    Tendsto (fun n => P.cut S n (fun i => F n i ^ 2)) atTop (𝓝 (P.second f)) := by
  refine P.limit_cut S hb (fun i => (ht i).pow 2) (fun n i hi => ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hF n i hi

theorem cut_projected (hr : P.Admissible R)
    (hc : ∀ n z, z ∈ S.copies.cells n → R z ∈ S.cells n) :
    Tendsto (fun n => P.finiteProjected R S n (F n)) atTop (𝓝 (P.projected R f)) := by
  have h : Tendsto (fun n => P.copies.cut S.copies n (cross R (F n)))
      atTop (𝓝 (P.copies.mean (cross R f))) := by
    refine P.copies.limit_cut S.copies hb (fun z => (ht z.1).mul (ht (R z))) ?_
    exact fun n z hz => P.cross_cap R hr (hF n _ (mem_product.mp hz).1)
      (hF n _ (hc n z hz))
  exact h.sub ((P.cut_first ht S hb hF).pow 2)

end Law

end EntropyIncrements.Gauss.Factors
