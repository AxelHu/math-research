import MultiplicativeConvolutions.FiniteEntropyComparison
import MultiplicativeConvolutions.FiniteEntropyCapacity

/-! Finite input, arbitrary report type (e.g. unbounded integer grid).
Only report fibers matter; no clipping hypothesis is needed. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteReportEntropy
open Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open scoped Classical BigOperators

variable {W A B : Type*} [Fintype W]

def mass (p : W→ℝ) (f : W→A) (a : A) : ℝ := ∑ x∈Finset.univ.filter (fun x=>f x=a),p x

def H (p : W→ℝ) (f : W→A) : ℝ := ∑ x,p x*(-Real.log (mass p f (f x)))

theorem H_fibers (p : W→ℝ) (f : W→A) (g : W→B) (h : ∀ x y,f x=f y ↔ g x=g y) : H p f=H p g := by
  unfold H
  apply Finset.sum_congr rfl
  intro x _
  have hm : mass p f (f x)=mass p g (g x) := by
    unfold mass
    congr 1
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,h]
  rw [hm]

theorem H_finite [Fintype A] (p : W→ℝ) (f : W→A) : H p f=entropy (mass p f) :=
  mean_log_price_is_entropy p f

abbrev Support (f : W→A) := ↥(Finset.univ.image f)
def restricted (f : W→A) (x : W) : Support f := ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

theorem H_restrict (p : W→ℝ) (f : W→A) : H p (restricted f)=H p f := by
  apply H_fibers
  intro x y
  exact Subtype.ext_iff

theorem pair_mass_marginal [Fintype B] (p : W→ℝ) (f : W→A) (g : W→B) (a : A) :
    marginal (fun u v=>mass p (fun x=>(f x,g x)) (u,v)) a=mass p f a := by
  unfold marginal mass
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x=a <;> simp [h,Prod.mk.injEq]

theorem H_pair_chain [Fintype A] [Fintype B] (p : W→ℝ) (hp : ∀ x,0≤p x) (f : W→A) (g : W→B) :
    H p (fun x=>(f x,g x))=H p f+
      ∑ a,marginal (fun u v=>mass p (fun x=>(f x,g x)) (u,v)) a *
        entropy (FiniteEntropyChain.cond (fun u v=>mass p (fun x=>(f x,g x)) (u,v)) a) := by
  let j (a : A) (b : B) := mass p (fun x=>(f x,g x)) (a,b)
  have hM : marginal j=mass p f := funext (pair_mass_marginal p f g)
  rw [H_finite,H_finite,←hM]
  exact entropy_joint_chain j fun _ _=>Finset.sum_nonneg fun x _=>hp x

theorem mass_test [Fintype A] (p : W→ℝ) (f : W→A) (φ : A→ℝ) :
    (∑ a,mass p f a*φ a)=∑ x,p x*φ (f x) := by
  rw [←Finset.sum_fiberwise Finset.univ f (fun x=>p x*φ (f x))]
  apply Finset.sum_congr rfl
  intro a _
  rw [mass,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx=>by rw [(Finset.mem_filter.mp hx).2]

theorem mass_sum [Fintype A] (p : W→ℝ) (f : W→A) : ∑ a,mass p f a=∑ x,p x := by
  simpa only [mul_one] using mass_test p f (fun _=>1)

end MultiplicativeConvolutions.FiniteReportEntropy
