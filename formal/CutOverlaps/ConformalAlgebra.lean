import CutOverlaps.ConformalReflections
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.RingTheory.Derivation.Lie

/-! Algebraic tangent directions are the invariant derivations
preserving the ideal of the semigroup. This definition allows direct
calculations without invoking an algebraic Lie group theorem. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

def act (A : Op ι) : Derivation ℂ (Test ι) (Test ι) :=
  mkDerivation ℂ fun i => ∑ k, C (A i.1 k) * X (k,i.2)

theorem act_X (A : Op ι) (i j : ι) :
    act A (X (i,j)) = ∑ k, C (A i k) * X (k,j) := mkDerivation_X ..

theorem act_add (A B : Op ι) : act (A+B) = act A + act B := by
  apply derivation_ext
  rintro ⟨i,j⟩
  simp only [act_X,add_apply,map_add,add_mul,Finset.sum_add_distrib,Derivation.add_apply]

theorem act_smul (c : ℂ) (A : Op ι) : act (c • A) = c • act A := by
  apply derivation_ext
  rintro ⟨i,j⟩
  rw [act_X,Derivation.smul_apply,act_X,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,mul_assoc,Algebra.smul_def,algebraMap_eq]

theorem act_twice (A B : Op ι) (i j : ι) :
    act B (act A (X (i,j))) = act (A*B) (X (i,j)) := by
  rw [act_X,act_X,map_sum]
  simp only [Derivation.leibniz,derivation_C,mul_zero,add_zero,smul_eq_mul,act_X,
    mul_apply,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem act_bracket (A B : Op ι) : act (A*B-B*A) = ⁅act B,act A⁆ := by
  apply derivation_ext
  rintro ⟨i,j⟩
  rw [Derivation.commutator_apply,act_twice,act_twice,act_X,act_X,act_X]
  simp only [sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]

omit [Fintype ι] in
def vanish (S : Set (Op ι)) (p : Test ι) := ∀ A ∈ S, evalP p A = 0

omit [Fintype ι] in
def closed (S : Set (Op ι)) := {A | ∀ p : Test ι, vanish S p → evalP p A = 0}

omit [Fintype ι] in
theorem subset_closed (S : Set (Op ι)) : S ⊆ closed S :=
  fun A h _ hp => hp A h

def tang (S : Set (Op ι)) : Submodule ℂ (Op ι) where
  carrier := {X | ∀ p : Test ι, vanish S p → vanish S (act X p)}
  zero_mem' := by
    intro p _ X _
    have id : act (0 : Op ι) = 0 := by
      simpa only [zero_smul] using act_smul 0 (0 : Op ι)
    rw [id,evalP]
    simp
  add_mem' := by
    intro A B h k p hp X hx
    rw [act_add,Derivation.add_apply,evalP,map_add]
    change evalP _ X + evalP _ X = _
    rw [h p hp X hx,k p hp X hx,add_zero]
  smul_mem' := by
    intro c A h p hp X hx
    rw [act_smul,Derivation.smul_apply,evalP,Algebra.smul_def,algebraMap_eq,map_mul,eval_C]
    change c * evalP _ X = _
    rw [h p hp X hx,mul_zero]

theorem bracket {S : Set (Op ι)} {A B : Op ι} (a : A ∈ tang S) (b : B ∈ tang S) :
    A*B-B*A ∈ tang S := by
  intro p hp X x
  rw [act_bracket,Derivation.commutator_apply,evalP,map_sub]
  change evalP _ X - evalP _ X = _
  rw [b _ (a p hp) X x,a _ (b p hp) X x,sub_zero]

theorem along {A : Op ι} {F : ℂ → Op ι} {z c : ℂ}
    (h : ∀ i j, HasDerivAt (fun s => F s i j) (c * (A * F z) i j) z)
    (p : Test ι) : HasDerivAt (fun s => evalP p (F s)) (c * evalP (act A p) (F z)) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [evalP,eval_C,derivation_C,map_zero,mul_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [evalP,map_add,mul_add]
    exact hp.add hq
  | mul_X p ij hp =>
    obtain ⟨i,j⟩ := ij
    have hf := hp.mul (h i j)
    simp only [evalP,map_mul,eval_X,Derivation.leibniz,smul_eq_mul,map_add,
      act_X,map_sum,eval_C,mul_apply] at hf ⊢
    apply hf.congr_deriv
    change _ + _ * (_ * _) = _
    ring

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! Integrating a rational path in an algebraic tangent direction.
Vanishing to order n for all polynomial tests implies vanishing to
order n+1, by applying the same assertion to their derivatives. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

open Filter Topology

theorem regular_at {f : ℂ → ℂ} (r : Regular f) : AnalyticAt ℂ f 0 := by
  obtain ⟨p,q,h⟩ := r
  have a : AnalyticAt ℂ (fun z => p.eval z) 0 :=
    AnalyticOnNhd.eval_polynomial p _ (Set.mem_univ _)
  have b : AnalyticAt ℂ (fun z => q.eval z) 0 :=
    AnalyticOnNhd.eval_polynomial q _ (Set.mem_univ _)
  have sub : 𝓝 (0:ℂ) ≤ marked := by
    conv_lhs => rw [←nhdsNE_sup_pure 0]
    exact le_sup_of_le_left (sup_le_sup (nhdsNE_le_cofinite _) le_rfl)
  apply (a.div b (endpoints.mp h).1.2.1).congr
  filter_upwards [h.filter_mono sub] with z hz
  exact hz.2.symm

theorem regular_unique {f : ℂ → ℂ} (r : Regular f) (h : ∀ᶠ z in 𝓝 (0:ℂ), f z = 0) :
    f 1 = 0 := by
  by_contra ne
  have n := r.large (Or.inr rfl) ne
  have z : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z = 0 := h.filter_mono nhdsWithin_le_nhds
  obtain ⟨w,a,b⟩ := (z.and (n.filter_mono (nhdsNE_le_cofinite _))).exists
  exact b a

theorem integrate {S : Set (Op ι)} {F : ℂ → Op ι} {c : ℂ → ℂ} {A : Op ι}
    (t : A ∈ tang S) (base : F 0 ∈ closed S)
    (r : ∀ i j, Regular (fun z => F z i j)) (a : AnalyticAt ℂ c 0)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i j,
      HasDerivAt (fun s => F s i j) (c z * (A * F z) i j) z) :
    F 1 ∈ closed S := by
  let f (p : Test ι) := fun z => evalP p (F z)
  have reg (p : Test ι) : Regular (f p) :=
    Regular.poly (x := fun z (a : ι × ι) => F z a.1 a.2) p (fun _ => r _ _)
  have ord (n : ℕ) (p : Test ι) (hp : vanish S p) : n ≤ analyticOrderAt (f p) 0 := by
    induction n generalizing p with
    | zero => simp
    | succ n ih =>
      have zero : f p 0 = 0 := base _ hp
      have dec : analyticOrderAt (deriv (f p)) 0 + 1 = analyticOrderAt (f p) 0 := by
        simpa [zero] using (regular_at (reg p)).analyticOrderAt_deriv_add_one
      have eq : deriv (f p) =ᶠ[𝓝 (0:ℂ)] c * f (act A p) := by
        filter_upwards [h] with z hz
        exact (along hz p).deriv
      rw [←dec,analyticOrderAt_congr eq,analyticOrderAt_mul a (regular_at (reg _)),
        Nat.cast_succ]
      exact add_le_add_left (le_add_left (ih _ (t _ hp))) _
  intro p hp
  apply regular_unique (reg p)
  rw [←analyticOrderAt_eq_top,ENat.eq_top_iff_forall_ge]
  exact fun n => ord n p hp

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! Infinitesimal rotations and the rational path of a pair of
reflections. An explicit logarithmic derivative avoids the exponential map. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
def skew (u v : Col ι) : Op ι := vecMulVec u v - vecMulVec v u

omit [Fintype ι] in
theorem skew_symm (u v : Col ι) : skew v u = -skew u v := by
  rw [skew,skew,neg_sub]

omit [Fintype ι] in
theorem skew_add (u v w : Col ι) : skew (u+v) w = skew u w + skew v w := by
  simp only [skew,add_vecMulVec,vecMulVec_add]
  abel

omit [Fintype ι] in
theorem skew_smul (c : ℂ) (u v : Col ι) : skew (c • u) v = c • skew u v := by
  rw [skew,skew,smul_vecMulVec,vecMulVec_smul,smul_sub]

omit [Fintype ι] in
theorem skew_shift (u v : Col ι) (s : ℂ) : skew u (v+s • u) = skew u v := by
  rw [skew_symm,skew_add,skew_smul,skew.eq_def u u,sub_self,smul_zero,add_zero,←skew_symm]

theorem skew_vec (u v w : Col ι) :
    skew u v *ᵥ w = (v ⬝ᵥ w) • u - (u ⬝ᵥ w) • v := by
  rw [skew,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec]
  funext i
  change u i * (v ⬝ᵥ w) - v i * (u ⬝ᵥ w) = (v ⬝ᵥ w) * u i - (u ⬝ᵥ w) * v i
  ring

theorem skew_bracket (u v x y : Col ι) :
    skew u v * skew x y - skew x y * skew u v =
    skew (skew u v *ᵥ x) y + skew x (skew u v *ᵥ y) := by
  have tr : (skew u v)ᵀ = -skew u v := by
    rw [skew,transpose_sub,transpose_vecMulVec,transpose_vecMulVec,neg_sub]
  have aux (z : Col ι) : z ᵥ* skew u v = -(skew u v *ᵥ z) := by
    rw [←mulVec_transpose,tr,neg_mulVec]
  rw [skew.eq_def x y,mul_sub,sub_mul,mul_vecMulVec,mul_vecMulVec,vecMulVec_mul,vecMulVec_mul,
    aux,aux]
  ext i j
  simp only [skew,add_apply,sub_apply,vecMulVec_apply,Pi.neg_apply]
  ring

theorem deriv_quad (v b : Col ι) (z : ℂ) :
    HasDerivAt (fun s : ℂ => (v + s • b) ⬝ᵥ (v + s • b)) (2 * (b ⬝ᵥ (v+z • b))) z := by
  have d (i : ι) : HasDerivAt (fun s : ℂ => (v+s • b) i) (b i) z := by
    simpa using ((hasDerivAt_id' z).mul_const (b i)).const_add (v i)
  unfold dotProduct
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply ((d i).mul (d i)).congr_deriv
  ring

theorem face_deriv (v b : Col ι) (z : ℂ) (pos : (v + z • b) ⬝ᵥ (v + z • b) ≠ 0)
    (i j : ι) : HasDerivAt (fun s : ℂ => face (v + s • b) i j)
      (2 / ((v+z • b) ⬝ᵥ (v+z • b)) * (skew b v * face (v+z • b)) i j) z := by
  let w := v + z • b
  have d (k : ι) : HasDerivAt (fun s : ℂ => (v+s • b) k) (b k) z := by
    simpa using ((hasDerivAt_id' z).mul_const (b k)).const_add (v k)
  have β := (hasDerivAt_const z (2:ℂ)).div (deriv_quad v b z) pos
  have e := (β.mul ((d i).mul (d j))).const_sub ((1 : Op ι) i j)
  apply e.congr_deriv
  change -(_ * (w i * w j) + _ * (b i * w j + w i * b j)) =
    2 / (w ⬝ᵥ w) * (skew b v * face w) i j
  rw [←skew_shift b v z]
  change _ = _ * (skew b w * face w) i j
  rw [face,mul_sub,mul_one,Matrix.mul_smul,skew,sub_mul,vecMulVec_mul_vecMulVec,
    vecMulVec_mul_vecMulVec]
  simp only [sub_apply,vecMulVec_apply,smul_apply,Pi.smul_apply,smul_eq_mul]
  change w ⬝ᵥ w ≠ 0 at pos
  change -((0 * (w ⬝ᵥ w) - 2 * (2 * (b ⬝ᵥ w))) / (w ⬝ᵥ w) ^ 2 * (w i * w j) +
    2 / (w ⬝ᵥ w) * (b i * w j + w i * b j)) = _
  field_simp
  ring

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! The tangent-space test for all special orthogonal matrices.
No connectedness or exponential map theorem is required. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

open Filter Topology

theorem append_deriv {F : ℂ → Op ι} {A : Op ι} {z c : ℂ}
    (h : ∀ i j, HasDerivAt (fun s => F s i j) (c * (A * F z) i j) z)
    (M : Op ι) (i j : ι) :
    HasDerivAt (fun s => (F s * M) i j) (c * (A * (F z * M)) i j) z := by
  rw [←Matrix.mul_assoc,mul_apply,Finset.mul_sum]
  simp only [mul_apply]
  apply HasDerivAt.fun_sum
  intro k _
  simpa only [mul_apply,mul_assoc] using (h i k).mul_const (M k j)

theorem follow_pair {S : Set (Op ι)} {u v : Col ι} {M : Op ι}
    (m : M ∈ closed S) (hu : u ⬝ᵥ u ≠ 0) (hv : v ⬝ᵥ v ≠ 0)
    (t : skew (u-v) v ∈ tang S) : face u * face v * M ∈ closed S := by
  let b := u-v
  let a (z : ℂ) := v + z • b
  let q (z : ℂ) := a z ⬝ᵥ a z
  let β (z : ℂ) := 2 / q z
  let F (z : ℂ) := face (a z) * (face v * M)
  have a₀ : a 0 = v := by simp [a]
  have a₁ : a 1 = u := by simp [a,b]
  have q₀ : q 0 ≠ 0 := by dsimp only [q]; rw [a₀]; exact hv
  have q₁ : q 1 ≠ 0 := by dsimp only [q]; rw [a₁]; exact hu
  have r (i : ι) : Regular (fun z => a z i) :=
    (Regular.const (v i)).add (Regular.arg.mul (Regular.const (b i)))
  have rq : Regular q := Regular.sum _ (fun i => (r i).mul (r i))
  have rd : Regular β := by
    simp only [β,div_eq_mul_inv]
    exact (Regular.const 2).mul (rq.inv q₀ q₁)
  have e (i j : ι) : Regular (fun z => face (a z) i j) := by
    simp only [face,sub_apply,smul_apply,smul_eq_mul,vecMulVec_apply]
    exact (Regular.const _).sub (rd.mul ((r i).mul (r j)))
  have ef (i j : ι) : Regular (fun z => F z i j) :=
    Regular.sum _ fun k => (e i k).mul (Regular.const ((face v * M) k j))
  have base : F 0 ∈ closed S := by
    dsimp only [F]
    rw [a₀,←Matrix.mul_assoc,face_sq hv,one_mul]
    exact m
  have target : F 1 ∈ closed S := by
    apply integrate t base ef (regular_at rd)
    filter_upwards [(regular_at rq).continuousAt.eventually_ne q₀] with z hz
    exact append_deriv (F := fun s => face (v+s • b)) (face_deriv v b z hz) (face v * M)
  dsimp only [F] at target
  rwa [a₁,←Matrix.mul_assoc] at target

theorem all_special {S : Set (Op ι)} (one : 1 ∈ closed S)
    (t : ∀ u v : Col ι, skew u v ∈ tang S) {M : Op ι} (h : SO M) : M ∈ closed S :=
  even (· ∈ closed S) one (fun _ _ hu hv _ hm => follow_pair hm hu hv (t _ _)) h

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! The polynomial closure of a semigroup of orthogonal matrices.
Finite-dimensional translation gives the inverse without appealing
to a chain condition on algebraic sets. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem transfer {S : Set (Op ι)} {A : Op ι} (a : A ∈ closed S)
    {F : Op ι → Op ι} (h : Param F) (p : Test ι) (z : ∀ B ∈ S, evalP p (F B) = 0) :
    evalP p (F A) = 0 := by
  obtain ⟨q,e⟩ := h.test p
  rw [←e]
  exact a q (fun B b => (e _).trans (z B b))

theorem closed_mul {S : Set (Op ι)} (mul : ∀ {X Y}, X ∈ S → Y ∈ S → X*Y ∈ S)
    {A B : Op ι} (a : A ∈ closed S) (b : B ∈ closed S) : A*B ∈ closed S := by
  intro p hp
  apply transfer a (Param.id.mul (Param.const B)) p
  intro X x
  apply transfer b ((Param.const X).mul Param.id) p
  exact fun Y y => hp _ (mul x y)

theorem closed_inv {S : Set (Op ι)} (mul : ∀ {X Y}, X ∈ S → Y ∈ S → X*Y ∈ S)
    {A : Op ι} (a : A ∈ S) (ort : Aᵀ * A = 1) : Aᵀ ∈ closed S := by
  intro p hp
  let t := p.totalDegree
  have eq : (zeroOn t S).map (shift t (A^2)) = zeroOn t S := by
    apply Submodule.eq_of_le_of_finrank_eq _ (shift_rank (orth_square ort) S)
    rintro _ ⟨q,hq,rfl⟩ X x
    rw [shift_eval,pow_two]
    exact hq _ (mul x (mul a a))
  let P : Escape.Bound ι t := ⟨p,(mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  have mem : P ∈ zeroOn t S := hp
  rw [←eq] at mem
  obtain ⟨q,hq,eq'⟩ := mem
  change evalP P.val Aᵀ = 0
  rw [←eq',shift_eval,pow_two,←Matrix.mul_assoc,ort,one_mul]
  exact hq A a

theorem closed_one {S : Set (Op ι)} (mul : ∀ {X Y}, X ∈ S → Y ∈ S → X*Y ∈ S)
    {A : Op ι} (a : A ∈ S) (ort : Aᵀ * A = 1) : 1 ∈ closed S := by
  rw [←ort]
  exact closed_mul mul (closed_inv mul a ort) (subset_closed _ a)

theorem closed_action {S : Set (Op ι)} (mul : ∀ {X Y}, X ∈ S → Y ∈ S → X*Y ∈ S)
    {A B : Op ι} (a : A ∈ S) (ort : Aᵀ * A = 1) (b : B ∈ closed S) :
    A*B*Aᵀ ∈ closed S :=
  closed_mul mul (closed_mul mul (subset_closed _ a) b) (closed_inv mul a ort)

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! Separating the two root components of an infinitesimal rotation.
Only the commutator of derivations and the dot product are needed. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

variable {S : Set (Op ι)} {u v x y : Col ι}

def directions (S : Set (Op ι)) (u : Col ι) : Submodule ℂ (Col ι) where
  carrier := {x | skew u x ∈ tang S}
  zero_mem' := by
    change skew u 0 ∈ tang S
    have z : skew u 0 = 0 := by
      ext i j
      simp [skew]
    rw [z]
    exact Submodule.zero_mem _
  add_mem' := by
    intro a b x y
    change skew u (a+b) ∈ tang S
    rw [skew_symm,skew_add,neg_add,←skew_symm,←skew_symm]
    exact (tang S).add_mem x y
  smul_mem' := by
    intro a b x
    change skew u (a • b) ∈ tang S
    rw [skew_symm,skew_smul,←smul_neg,←skew_symm]
    exact (tang S).smul_mem _ x

theorem diag (S : Set (Op ι)) (u : Col ι) : u ∈ directions S u := by
  change skew u u ∈ tang S
  rw [skew,sub_self]
  exact Submodule.zero_mem _

theorem swap (h : x ∈ directions S u) : u ∈ directions S x := by
  change skew x u ∈ tang S
  rw [skew_symm u x]
  exact (tang S).neg_mem h

structure Poles (S : Set (Op ι)) (u v : Col ι) : Prop where
  first : u ⬝ᵥ u = 0
  second : v ⬝ᵥ v = 0
  cross : u ⬝ᵥ v = 1
  start : v ∈ directions S u

namespace Poles

theorem symm (h : Poles S u v) : Poles S v u :=
  ⟨h.second,h.first,(dotProduct_comm ..).trans h.cross,swap h.start⟩

theorem first_vec (h : Poles S u v) : skew u v *ᵥ u = u := by
  rw [skew_vec,h.symm.cross,h.first,one_smul,zero_smul,sub_zero]

theorem second_vec (h : Poles S u v) : skew u v *ᵥ v = -v := by
  rw [skew_vec,h.cross,h.second,one_smul,zero_smul,zero_sub]

theorem project (h : Poles S u v) (m : y ∈ directions S x) :
    skew x y *ᵥ v ∈ directions S u := by
  let U := skew u v
  let C := skew x y
  let a := C *ᵥ u
  let b := C *ᵥ v
  have ua : u ⬝ᵥ a = 0 := by
    dsimp only [a,C]
    rw [skew_vec,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm y u,dotProduct_comm x u,mul_comm,sub_self]
  have vb : v ⬝ᵥ b = 0 := by
    dsimp only [b,C]
    rw [skew_vec,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm y v,dotProduct_comm x v,mul_comm,sub_self]
  have a₁ : U *ᵥ a = (v ⬝ᵥ a) • u := by
    dsimp only [U]
    rw [skew_vec,ua,zero_smul,sub_zero]
  have b₁ : U *ᵥ b = -(u ⬝ᵥ b) • v := by
    dsimp only [U]
    rw [skew_vec,vb,zero_smul,zero_sub,neg_smul]
  have first : skew a v + skew u b ∈ tang S := by
    rw [←skew_bracket]
    exact bracket m h.start
  have second := bracket (A := U) h.start first
  rw [mul_add,add_mul,add_sub_add_comm,skew_bracket,skew_bracket,a₁,b₁,
    h.first_vec,h.second_vec] at second
  have turn (t : ℂ) (w z : Col ι) : skew w (t • z) = t • skew w z := by
    rw [skew_symm,skew_smul,←smul_neg,←skew_symm]
  rw [skew_smul,show -v = (-1:ℂ) • v by rw [neg_one_smul],turn,turn,neg_one_smul] at second
  change skew u b ∈ tang S
  apply (Submodule.smul_mem_iff (tang S) (by norm_num : (2:ℂ) ≠ 0)).mp
  have e : (2:ℂ) • skew u b = (skew a v + skew u b) +
      ((v ⬝ᵥ a) • skew u v + -skew a v + (skew u b + -(u ⬝ᵥ b) • skew u v)) -
        ((v ⬝ᵥ a) - (u ⬝ᵥ b)) • skew u v := by module
  rw [e]
  exact (tang S).sub_mem ((tang S).add_mem first second) ((tang S).smul_mem _ h.start)

end Poles

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! A recurrent compact factor can be separated from a contracting
scalar by peeling off the lowest exponent. No diagonalization or
classification of compact representations is used. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

open Filter Topology

variable {T : Type*} [TopologicalSpace T]

inductive Series (T : Type*) [TopologicalSpace T] : (T → ℂ → ℂ) → Prop
  | zero : Series T (fun _ _ => 0)
  | step {a : T → ℂ} {F : T → ℂ → ℂ} (h : Continuous a) (r : Series T F) :
      Series T (fun x z => a x + z * F x z)

namespace Series

variable {F G : T → ℂ → ℂ}

theorem constant {a : T → ℂ} (h : Continuous a) : Series T (fun x _ => a x) := by
  simpa only [mul_zero,add_zero] using step h (zero (T := T))

theorem up (h : Series T F) : Series T (fun x z => z * F x z) := by
  simpa only [zero_add] using step (continuous_const (y := (0:ℂ))) h

theorem add (h : Series T F) (k : Series T G) :
    Series T (fun x z => F x z + G x z) := by
  induction h generalizing G with
  | zero => simpa only [zero_add] using k
  | @step a F ha hf ih =>
    cases k with
    | zero => simpa only [add_zero] using step ha hf
    | @step b G hb hg =>
      have e : (fun x z => a x + z * F x z + (b x + z * G x z)) =
          (fun x z => (a x + b x) + z * (F x z + G x z)) := by
        funext x z
        ring
      rw [e]
      exact step (ha.add hb) (ih hg)

theorem left {a : T → ℂ} (ha : Continuous a) (h : Series T F) :
    Series T (fun x z => a x * F x z) := by
  induction h with
  | zero => simpa only [mul_zero] using zero (T := T)
  | @step b G hb _ ih =>
    have e : (fun x z => a x * (b x + z * G x z)) =
        (fun x z => a x * b x + z * (a x * G x z)) := by
      funext x z
      ring
    rw [e]
    exact step (ha.mul hb) ih

theorem mul (h : Series T F) (k : Series T G) :
    Series T (fun x z => F x z * G x z) := by
  induction h with
  | zero => simpa only [zero_mul] using zero (T := T)
  | @step a F ha _ ih =>
    simp only [add_mul,mul_assoc]
    exact (left ha k).add ih.up

theorem power (h : Series T F) (n : ℕ) :
    Series T (fun x z => z^n * F x z) := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ n ih => simpa only [pow_succ',mul_assoc] using ih.up

theorem continuous (h : Series T F) : Continuous (fun p : T × ℂ => F p.1 p.2) := by
  induction h with
  | zero => exact continuous_const
  | step ha _ ih => exact (ha.comp continuous_fst).add (continuous_snd.mul ih)

theorem peel {x : ℕ → T} {s : ℕ → ℂ}
    (recurs : ∀ k, ∃ φ : ℕ → ℕ, Tendsto (fun n => (x (φ n),s (φ n))) atTop (𝓝 (x k,0)))
    (nz : ∀ n, s n ≠ 0) (h : Series T F) (e : ∀ n, F (x n) (s n) = 0) :
    ∀ k z, F (x k) z = 0 := by
  induction h with
  | zero => exact fun _ _ => rfl
  | @step a F ha hf ih =>
    have base (k : ℕ) : a (x k) = 0 := by
      obtain ⟨φ,hφ⟩ := recurs k
      have t := ((step ha hf).continuous.tendsto _).comp hφ
      have w := tendsto_nhds_unique t ((tendsto_const_nhds (x := (0:ℂ))).congr
        (fun n => (e (φ n)).symm))
      simpa only [zero_mul,add_zero] using w
    have next (n : ℕ) : F (x n) (s n) = 0 := by
      have v : a (x n) + s n * F (x n) (s n) = 0 := e n
      rw [base,zero_add] at v
      exact (mul_eq_zero.mp v).resolve_left (nz _)
    intro k z
    simp only [base,ih next,mul_zero,add_zero]
end Series

def Laurent (f : T → ℂ → ℂ) : Prop :=
  ∃ n : ℕ, ∃ F, Series T F ∧ ∀ x z, z ≠ 0 → F x z = z^n * f x z

namespace Laurent
variable {f g : T → ℂ → ℂ}

theorem add (hf : Laurent f) (hg : Laurent g) : Laurent (fun x z => f x z + g x z) := by
  obtain ⟨n,F,h,e⟩ := hf
  obtain ⟨m,G,k,d⟩ := hg
  refine ⟨m+n,_,(h.power m).add (k.power n),?_⟩
  intro x z nz
  rw [e _ _ nz,d _ _ nz,pow_add]
  ring

theorem mul (hf : Laurent f) (hg : Laurent g) : Laurent (fun x z => f x z * g x z) := by
  obtain ⟨n,F,h,e⟩ := hf
  obtain ⟨m,G,k,d⟩ := hg
  refine ⟨n+m,_,h.mul k,?_⟩
  intro x z nz
  rw [e _ _ nz,d _ _ nz,pow_add]
  ring

theorem poly {J : Type*} {a : T → ℂ → J → ℂ} (p : MvPolynomial J ℂ)
    (h : ∀ j, Laurent (fun x z => a x z j)) : Laurent (fun x z => eval (a x z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,_,Series.constant (continuous_const (y := c)),?_⟩
    intro x z _
    simp only [eval_C,pow_zero,one_mul]
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ i hp => simpa only [map_mul,eval_X] using hp.mul (h i)

theorem separate {x : ℕ → T} {s : ℕ → ℂ}
    (recurs : ∀ k, ∃ φ : ℕ → ℕ, Tendsto (fun n => (x (φ n),s (φ n))) atTop (𝓝 (x k,0)))
    (nz : ∀ n, s n ≠ 0) (h : Laurent f) (e : ∀ n, f (x n) (s n) = 0) :
    ∀ k z, z ≠ 0 → f (x k) z = 0 := by
  obtain ⟨n,F,w,d⟩ := h
  have ez (j : ℕ) : F (x j) (s j) = 0 := by rw [d _ _ (nz j),e,mul_zero]
  intro k z ne
  have y := w.peel recurs nz ez k z
  rw [d _ _ ne] at y
  exact (mul_eq_zero.mp y).resolve_left (pow_ne_zero _ ne)
end Laurent

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! Nonzero transverse components on both sides identify the two
root spaces. It suffices to exhibit one nonisotropic vector on
each side. This formulation also works directly over the complex field. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

variable {S : Set (Op ι)} {u v x y : Col ι}

theorem close_left (a : y ∈ directions S x) (b : v ∈ directions S u)
    (e : skew x y *ᵥ v ∈ directions S u) : v ∈ directions S (skew x y *ᵥ u) := by
  have f := bracket a b
  rw [skew_bracket] at f
  exact ((tang S).add_mem_iff_left e).mp f

theorem close_right (a : y ∈ directions S x) (b : v ∈ directions S u)
    (e : v ∈ directions S (skew x y *ᵥ u)) : skew x y *ᵥ v ∈ directions S u := by
  have f := bracket a b
  rw [skew_bracket] at f
  exact ((tang S).add_mem_iff_right e).mp f

omit [Fintype ι] in
theorem cancel_sub {U : Submodule ℂ (Col ι)} {a : ℂ}
    (h : x - a • y ∈ U) (hx : x ∈ U) (ha : a ≠ 0) : y ∈ U := by
  have e := U.sub_mem hx h
  rw [sub_sub_cancel] at e
  exact (U.smul_mem_iff ha).mp e

namespace Poles

def Witness (S : Set (Op ι)) (u v : Col ι) : Prop :=
  ∃ x : Col ι, x ∈ directions S u ∧ u ⬝ᵥ x = 0 ∧ v ⬝ᵥ x = 0 ∧ x ⬝ᵥ x ≠ 0

theorem witness (h : Poles S u v) (k : Poles S x y) (xv : x ⬝ᵥ v ≠ 0)
    (yv : y ⬝ᵥ v ≠ 0) : Witness S u v := by
  let z := skew x y *ᵥ v
  have m : z ∈ directions S u := h.project k.start
  have vz : v ⬝ᵥ z = 0 := by
    dsimp only [z]
    rw [skew_vec,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm y v,dotProduct_comm x v,mul_comm,sub_self]
  have nz : z ⬝ᵥ z ≠ 0 := by
    have e : z ⬝ᵥ z = -2 * (x ⬝ᵥ v) * (y ⬝ᵥ v) := by
      dsimp only [z]
      simp only [skew_vec,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
        smul_eq_mul,k.first,k.second,k.cross,k.symm.cross]
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by norm_num) xv) yv
  refine ⟨z - (u ⬝ᵥ z) • v, (directions S u).sub_mem m
    ((directions S u).smul_mem _ h.start),?_,?_,?_⟩
  · rw [dotProduct_sub,dotProduct_smul,h.cross,smul_eq_mul,mul_one,sub_self]
  · rw [dotProduct_sub,dotProduct_smul,h.second,vz,smul_zero,sub_zero]
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,h.second,
    dotProduct_comm z v,vz,smul_zero,sub_zero]
  exact nz

theorem mixed (h : Poles S u v) (a : x ∈ directions S u) (b : y ∈ directions S v)
    (vx : v ⬝ᵥ x = 0) (uy : u ⬝ᵥ y = 0) : y ∈ directions S x := by
  have e : skew u x *ᵥ y ∈ directions S v := by
    rw [skew_vec,uy,zero_smul,sub_zero]
    exact (directions S v).smul_mem _ h.symm.start
  have f := close_left a b e
  rw [skew_vec,dotProduct_comm x v,vx,h.cross,zero_smul,one_smul,zero_sub] at f
  have g := swap f
  rw [Submodule.neg_mem_iff] at g
  exact swap g

theorem contain (h : Poles S u v) (live : Witness S u v) :
    directions S v ≤ directions S u := by
  obtain ⟨x,a,ux,vx,nz⟩ := live
  intro y hy
  let z := y - (u ⬝ᵥ y) • v
  have uz : u ⬝ᵥ z = 0 := by
    dsimp only [z]
    rw [dotProduct_sub,dotProduct_smul,h.cross,smul_eq_mul,mul_one,sub_self]
  have e := h.mixed a ((directions S v).sub_mem hy
    ((directions S v).smul_mem (u ⬝ᵥ y) (diag S v))) vx uz
  have p : skew x z *ᵥ u = 0 := by
    rw [skew_vec,dotProduct_comm z u,dotProduct_comm x u,ux,uz,zero_smul,zero_smul,sub_zero]
  have f : skew x z *ᵥ x ∈ directions S u := by
    apply close_right e a
    rw [p]
    exact swap (Submodule.zero_mem _)
  rw [skew_vec] at f
  have on := cancel_sub f ((directions S u).smul_mem _ a) nz
  have all := (directions S u).add_mem on ((directions S u).smul_mem (u ⬝ᵥ y) h.start)
  simpa only [z,sub_add_cancel] using all

end Poles

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! Recovering the attracting orbit by two applications of a
conjugate infinitesimal dilation. This avoids a decomposition into
irreducible subrepresentations. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

variable {S : Set (Op ι)} {u v x y : Col ι}

namespace Poles

theorem together (h : Poles S u v) (eq : directions S u = directions S v)
    (a : x ∈ directions S u) (b : y ∈ directions S u) : y ∈ directions S x := by
  let p := x - (v ⬝ᵥ x) • u
  let q := y - (u ⬝ᵥ y) • v
  have vp : v ⬝ᵥ p = 0 := by
    dsimp only [p]
    rw [dotProduct_sub,dotProduct_smul,h.symm.cross,smul_eq_mul,mul_one,sub_self]
  have uq : u ⬝ᵥ q = 0 := by
    dsimp only [q]
    rw [dotProduct_sub,dotProduct_smul,h.cross,smul_eq_mul,mul_one,sub_self]
  have r : p ∈ directions S u :=
    (directions S u).sub_mem a ((directions S u).smul_mem _ (diag S u))
  have s : q ∈ directions S v :=
    (directions S v).sub_mem (eq ▸ b) ((directions S v).smul_mem _ (diag S v))
  have qx : q ∈ directions S x := by
    apply swap
    have t := (directions S q).add_mem (swap (h.mixed r s vp uq))
      ((directions S q).smul_mem (v ⬝ᵥ x) (swap (show q ∈ directions S u by rw [eq]; exact s)))
    simpa only [p,sub_add_cancel] using t
  have t := (directions S x).add_mem qx ((directions S x).smul_mem (u ⬝ᵥ y)
    (swap (show x ∈ directions S v by rw [←eq]; exact a)))
  simpa only [q,sub_add_cancel] using t

theorem invariant (h : Poles S u v) (eq : directions S u = directions S v)
    (b : y ∈ directions S x) {z : Col ι} (hz : z ∈ directions S u) :
    skew x y *ᵥ z ∈ directions S u := by
  apply close_right b hz
  exact h.together eq (eq.symm ▸ h.symm.project b) hz

theorem eigenline (h : Poles S u v) (eq : directions S u = directions S v)
    (k : Poles S x y) {z : Col ι} (hz : z ∈ directions S u) (ne : y ⬝ᵥ z ≠ 0) :
    x ∈ directions S u := by
  have step := h.invariant eq k.start hz
  have t := (directions S u).add_mem step (h.invariant eq k.start step)
  have identity : skew x y *ᵥ z + skew x y *ᵥ (skew x y *ᵥ z) = (2 * (y ⬝ᵥ z)) • x := by
    rw [skew_vec x y z,mulVec_sub,mulVec_smul,mulVec_smul,k.first_vec,k.second_vec]
    module
  rw [identity] at t
  exact ((directions S u).smul_mem_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) ne)).mp t

theorem exhaust (h : Poles S u v) (a : Witness S u v) (b : Witness S v u)
    (span : Submodule.span ℂ {x : Col ι | ∃ y : Col ι, Poles S x y ∧
      (y ⬝ᵥ v ≠ 0 ∨ y ⬝ᵥ u ≠ 0)} = ⊤) (one : 1 ∈ closed S) :
    ∀ M : Op ι, SO M → M ∈ closed S := by
  have eq := le_antisymm (h.symm.contain b) (h.contain a)
  have top : directions S u = ⊤ := by
    rw [eq_top_iff,←span,Submodule.span_le]
    rintro x ⟨y,k,w|w⟩
    · exact h.eigenline eq k h.start w
    exact h.eigenline eq k (diag S u) w
  intro M m
  apply all_special one _ m
  intro x y
  apply h.together eq (x := x) (y := y) <;> rw [top] <;> exact Submodule.mem_top
end Poles

end Axis
end CutOverlaps.PlaceSelect.Flags
end
