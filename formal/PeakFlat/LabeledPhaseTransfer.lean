import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! Transfer operators for a finite labeled Markov path, with exact
norm and phase perturbation estimates, including parallel labels. -/
noncomputable section
namespace PeakFlat.LabeledPhaseTransfer
open Finset
variable {S E : Type*} [Fintype S] [Fintype E]

def stepLinear (p : S→E→ℝ) (next : S→E→S) (a : S→E→ℂ) :
    (S→ℂ)→ₗ[ℂ](S→ℂ) where
  toFun v s := ∑ e,(p s e:ℂ)*a s e*v (next s e)
  map_add' v w := by ext s; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c v := by
    ext s
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _=>by ring

theorem stepLinear_norm (p : S→E→ℝ) (next : S→E→S) (a : S→E→ℂ)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1) {B : ℝ}
    (hB : 0≤B) (ha : ∀ s e,‖a s e‖≤B) (v : S→ℂ) :
    ‖stepLinear p next a v‖≤B*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg _))).mpr
  intro s
  change ‖∑ e,(p s e:ℂ)*a s e*v (next s e)‖≤_
  refine (norm_sum_le _ _).trans ?_
  nth_rw 1 [← one_mul (B*‖v‖),←hm s,Finset.sum_mul]
  exact sum_le_sum fun e _=> by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp s e),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hp s e)
    exact mul_le_mul (ha s e) (norm_le_pi_norm v (next s e)) (norm_nonneg _) hB

def step (p : S→E→ℝ) (next : S→E→S) (a : S→E→ℂ)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1) {B : ℝ}
    (hB : 0≤B) (ha : ∀ s e,‖a s e‖≤B) : (S→ℂ)→L[ℂ](S→ℂ) :=
  (stepLinear p next a).mkContinuous B (stepLinear_norm p next a hp hm hB ha)

theorem step_norm (p : S→E→ℝ) (next : S→E→S) (a : S→E→ℂ)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1) {B : ℝ}
    (hB : 0≤B) (ha : ∀ s e,‖a s e‖≤B) :
    ‖step p next a hp hm hB ha‖≤B := LinearMap.mkContinuous_norm_le _ hB _

theorem step_sub_bound (p : S→E→ℝ) (next : S→E→S) (a b : S→E→ℂ)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1) {B₁ B₂ δ : ℝ}
    (hB₁ : 0≤B₁) (ha : ∀ s e,‖a s e‖≤B₁) (hB₂ : 0≤B₂) (hb : ∀ s e,‖b s e‖≤B₂)
    (hδ : 0≤δ) (hAb : ∀ s e,‖a s e-b s e‖≤δ) :
    ‖step p next a hp hm hB₁ ha-step p next b hp hm hB₂ hb‖≤δ := by
  have he : step p next a hp hm hB₁ ha-step p next b hp hm hB₂ hb =
      step p next (fun s e=>a s e-b s e) hp hm hδ hAb := by
    ext v s
    change (∑ e,(p s e:ℂ)*a s e*v (next s e))-(∑ e,(p s e:ℂ)*b s e*v (next s e)) = _
    change _ = ∑ e,(p s e:ℂ)*(a s e-b s e)*v (next s e)
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun _ _=>by ring
  rw [he]
  exact step_norm _ _ _ _ _ _ _

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def products (a : ℕ→X→L[ℂ] X) : ℕ→ℕ→X→L[ℂ] X
  | _, 0 => ContinuousLinearMap.id ℂ X
  | t, n+1 => (a t).comp (products a (t+1) n)

theorem products_norm_le_one (a : ℕ→X→L[ℂ] X) (ha : ∀ j,‖a j‖≤1) :
    ∀ t n,‖products a t n‖≤1 := by
  intro t n
  induction n generalizing t with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) (ih (t+1))).trans (ha t)

theorem products_difference (a b : ℕ→X→L[ℂ] X) (ha : ∀ j,‖a j‖≤1) (hb : ∀ j,‖b j‖≤1)
    (err : ℕ→ℝ) (h : ∀ j,‖a j-b j‖≤err j) :
    ∀ t n,‖products a t n-products b t n‖≤∑ j∈range n,err (t+j) := by
  intro t n
  induction n generalizing t with
  | zero => simp [products]
  | succ n ih =>
    simp only [products]
    have e : (a t).comp (products a (t+1) n)-(b t).comp (products b (t+1) n) =
      (a t-b t).comp (products a (t+1) n)+(b t).comp (products a (t+1) n-products b (t+1) n) := by
      ext x
      simp
    rw [e]
    have h1 : ‖(a t-b t).comp (products a (t+1) n)‖≤err t :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_of_le_one_right (norm_nonneg _) (products_norm_le_one a ha _ _)).trans (h t)
    have h2 : ‖(b t).comp (products a (t+1) n-products b (t+1) n)‖≤∑ j∈range n,err (t+1+j) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) (hb t)).trans (ih (t+1))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [sum_range_succ']
    simp only [Nat.add_assoc,Nat.add_comm 1,Nat.add_zero]
    rw [add_comm]

#print axioms step_sub_bound
#print axioms products_difference
end PeakFlat.LabeledPhaseTransfer
