import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A finite continuous entropy test gives a neighbourhood certificate for a uniform linear lower bound at every larger scale. The additive constant may depend on the neighbourhood. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformEntropyCertificate
open Set Filter Topology
variable {X : Type*} [TopologicalSpace X]
theorem iterate_nat (F : ℕ→ℝ) (c : ℝ) (h0 : ∀ n,0≤F n) (hadd : ∀ a b,F a+F b-c≤F (a+b)) (k r m : ℕ) :
    (m:ℝ)*(F k-c)≤F (r+m*k):=by
  induction m with
  | zero=>simpa using h0 r
  | succ m ih=>
    rw [Nat.succ_mul,←Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
    linarith only [ih,hadd (r+m*k) k]
theorem local_lower (J F : ℕ→X→ℝ) (D : X→ℝ) (T : Set X) (a c : ℝ)
    (hJ : ∀ n,Continuous (J n)) (h0 : ∀ x∈T,∀ n,0≤F n x)
    (hadd : ∀ x∈T,∀ m n,F m x+F n x-c≤F (m+n) x)
    (hgap : ∀ x∈T,∀ n,|J n x-F n x|≤a)
    {x : X} (hr : Tendsto (fun n : ℕ=>J n x/n) atTop (𝓝 (D x)))
    {u : ℝ} (hu : 0≤u) (hd : u<D x) :
    ∃ O : Set X,IsOpen O ∧ x∈O ∧ ∃ M : ℝ,∀ y∈O, y∈T→∀ n : ℕ,u*n-M≤J n y:=by
  have hz : Tendsto (fun n : ℕ=>(a+c)/(n:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ=>J n x/n-(a+c)/n) atTop (𝓝 (D x)):=by simpa only [sub_zero] using hr.sub hz
  obtain ⟨k,hlt,hk⟩:=(hlim.eventually (lt_mem_nhds hd) |>.and (eventually_gt_atTop (0:ℕ))).exists
  have hk' : 0<(k:ℝ):=Nat.cast_pos.mpr hk
  have hx : u*k+(a+c)<J k x:=by
    rw [←sub_div,lt_div_iff₀ hk'] at hlt
    linarith only [hlt]
  let O:={y | u*(k:ℝ)+(a+c)<J k y}
  refine ⟨O,isOpen_lt continuous_const (hJ k),hx,u*k+a,fun y hy hT n=>?_⟩
  have htest : u*k+(a+c)<J k y:=hy
  have hin : u*k≤F k y-c:=by linarith only [htest,(abs_le.mp (hgap y hT k)).2]
  have h₁:=iterate_nat (fun n=>F n y) c (h0 y hT) (hadd y hT) k (n%k) (n/k)
  rw [Nat.mul_comm (n/k) k,Nat.mod_add_div n k] at h₁
  have h₂:=mul_le_mul_of_nonneg_left hin (Nat.cast_nonneg (α:=ℝ) (n/k))
  have h₃ : ((n%k:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast (Nat.mod_lt n hk).le
  have h₄ : ((n%k:ℕ):ℝ)+(k:ℝ)*((n/k:ℕ):ℝ)=(n:ℝ):=by exact_mod_cast Nat.mod_add_div n k
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hu,congrArg (u*·) h₄,(abs_le.mp (hgap y hT n)).1]
end MultiplicativeConvolutions.UniformEntropyCertificate
