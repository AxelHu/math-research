import CutOverlaps.ConformalMinors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Reflections for the complex bilinear dot product. All orthogonality tests
use the matrix transpose. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Escape

variable {ι : Type*} [Fintype ι]

def face (u : Col ι) : Op ι := 1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u

variable {u v : Col ι} {M : Op ι}

theorem face_vec (u v : Col ι) :
    face u *ᵥ v = v - (2 / (u ⬝ᵥ u) * (u ⬝ᵥ v)) • u := by
  rw [face,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec,←smul_smul]
  congr 2
  ext i
  exact mul_comm _ _

theorem face_det (hu : u ⬝ᵥ u ≠ 0) : (face u).det = -1 := by
  have h : face u = 1 + replicateCol Unit ((-(2 / (u ⬝ᵥ u))) • u) * replicateRow Unit u := by
    ext i j
    simp [face,mul_apply,vecMulVec_apply,sub_eq_add_neg,mul_assoc]
  rw [h,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul]
  field_simp
  ring

theorem face_T (u : Col ι) : (face u)ᵀ = face u := by
  rw [face,transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec]

theorem face_self (hu : u ⬝ᵥ u ≠ 0) : face u *ᵥ u = -u := by
  rw [face_vec,div_mul_cancel₀ _ hu]
  module

theorem face_fix (h : u ⬝ᵥ v = 0) : face u *ᵥ v = v := by
  rw [face_vec,h,mul_zero,zero_smul,sub_zero]

theorem face_sq (hu : u ⬝ᵥ u ≠ 0) : face u * face u = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [←mulVec_mulVec,face_vec u v,mulVec_sub,mulVec_smul,face_self hu,
    face_vec,one_mulVec]
  module

theorem face_SO (hu : u ⬝ᵥ u ≠ 0) (hv : v ⬝ᵥ v ≠ 0) : SO (face u * face v) := by
  constructor
  · rw [transpose_mul,face_T,face_T,Matrix.mul_assoc,←Matrix.mul_assoc (face u),
      face_sq hu,one_mul,face_sq hv]
  · rw [det_mul,face_det hu,face_det hv,neg_mul_neg,one_mul]

theorem preserve (hM : Mᵀ * M = 1) (u v : Col ι) :
    (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ v := by
  rw [←vecMul_transpose M u,←dotProduct_mulVec,mulVec_mulVec,hM,one_mulVec]

theorem face_commute (hM : Mᵀ * M = 1) (u : Col ι) :
    M * face u = face (M *ᵥ u) * M := by
  apply Matrix.mulVec_injective
  funext v
  rw [←mulVec_mulVec,←mulVec_mulVec,face_vec,face_vec,mulVec_sub,mulVec_smul,
    preserve hM,preserve hM]

theorem face_scale {a : ℂ} (ha : a ≠ 0) (hu : u ⬝ᵥ u ≠ 0) :
    face (a • u) = face u := by
  ext i j
  simp only [face,sub_apply,smul_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    smul_dotProduct,dotProduct_smul]
  field_simp

theorem face_normalize (hu : u ⬝ᵥ u ≠ 0) :
    ∃ w : Col ι, w ⬝ᵥ w = 1 ∧ face w = face u := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (u ⬝ᵥ u)⁻¹ zero_lt_two
  have an : a ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at ha
    exact (inv_ne_zero hu) ha.symm
  refine ⟨a • u,?_,face_scale an hu⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←pow_two,ha,
    inv_mul_cancel₀ hu]

theorem face_neg (u : Col ι) : face (-u) = face u := by
  simp [face,vecMulVec]

theorem face_sub (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hne : (u-v) ⬝ᵥ (u-v) ≠ 0) : face (u-v) *ᵥ u = v := by
  have e : 2 * ((u-v) ⬝ᵥ u) = (u-v) ⬝ᵥ (u-v) := by
    rw [sub_dotProduct,dotProduct_sub,sub_dotProduct,sub_dotProduct,hu,hv,
      dotProduct_comm v u]
    ring
  rw [face_vec,div_mul_eq_mul_div,e,div_self hne,one_smul,sub_sub_cancel]

theorem choose_sign (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ∃ w : Col ι, w ⬝ᵥ w = 1 ∧ (w = v ∨ w = -v) ∧ (u-w) ⬝ᵥ (u-w) ≠ 0 := by
  by_cases h : (u-v) ⬝ᵥ (u-v) = 0
  · refine ⟨-v,by simp [hv],Or.inr rfl,?_⟩
    intro h'
    simp only [sub_neg_eq_add,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,
      hu,hv] at h h'
    have : (4:ℂ) = 0 := by linear_combination h + h'
    exact (by norm_num : (4:ℂ) ≠ 0) this
  · exact ⟨v,hv,Or.inl rfl,h⟩

end Escape
end CutOverlaps.PlaceSelect.Flags
end

/-! Induction on the coordinate vectors that still have to be fixed
gives a reflection factorization in the original coordinates. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Escape

variable {ι : Type*} [Fintype ι]

def axis (i : ι) : Col ι := Pi.single i 1

theorem axis_self (i : ι) : axis i ⬝ᵥ axis i = 1 := by
  simp [axis]

theorem axis_ne (i : ι) : axis i ⬝ᵥ axis i ≠ 0 := by
  rw [axis_self]
  exact one_ne_zero

theorem axis_dot {i j : ι} (h : i ≠ j) : axis i ⬝ᵥ axis j = 0 := by
  simp [axis,h.symm]

inductive Generated : Op ι → Prop
  | one : Generated 1
  | step {M : Op ι} (u : Col ι) (hu : u ⬝ᵥ u ≠ 0) (h : Generated M) :
      Generated (face u * M)

variable {M : Op ι}

theorem step_orth (hM : Mᵀ * M = 1) {v : Col ι} (hv : v ⬝ᵥ v ≠ 0) :
    (face v * M)ᵀ * (face v * M) = 1 := by
  rw [transpose_mul,face_T,Matrix.mul_assoc,←Matrix.mul_assoc (face v),
    face_sq hv,one_mul,hM]

theorem undo {v : Col ι} (hv : v ⬝ᵥ v ≠ 0)
    (h : Generated (face v * M)) : Generated M := by
  have step := Generated.step v hv h
  rwa [←Matrix.mul_assoc,face_sq hv,one_mul] at step

theorem generate_on (s : Finset ι) (hM : Mᵀ * M = 1)
    (fix : ∀ i ∉ s, M *ᵥ axis i = axis i) : Generated M := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    have id : M = 1 := Matrix.ext_of_mulVec_single fun i => by
      rw [one_mulVec]
      exact fix i (Finset.notMem_empty _)
    exact id.symm ▸ Generated.one
  | @insert i t hi ih =>
    let u := M *ᵥ axis i
    have hu : u ⬝ᵥ u = 1 := (preserve hM _ _).trans (axis_self i)
    obtain ⟨w,hw,sign,pos⟩ := choose_sign hu (axis_self i)
    let N := face (u-w) * M
    have out : ∀ j ∉ t, j ≠ i → N *ᵥ axis j = axis j := by
      intro j hj ne
      have fr := fix j (by simp [hj,ne])
      have p : u ⬝ᵥ axis j = 0 := by
        have hh := preserve hM (axis i) (axis j)
        rw [fr,axis_dot ne.symm] at hh
        exact hh
      dsimp only [N]
      rw [←mulVec_mulVec,fr]
      apply face_fix
      rw [sub_dotProduct,p]
      rcases sign with e|e <;> simp [e,axis_dot ne.symm]
    have val : N *ᵥ axis i = w := by
      dsimp only [N]
      rw [←mulVec_mulVec]
      exact face_sub hu hw pos
    have hn := step_orth hM pos
    apply undo pos
    rcases sign with sign|sign
    · apply ih hn
      intro j hj
      by_cases h : j = i
      · subst j
        exact val.trans sign
      exact out j hj h
    · apply undo (axis_ne i)
      apply ih (step_orth hn (axis_ne i))
      intro j hj
      change (face (axis i) * N) *ᵥ _ = _
      rw [←mulVec_mulVec]
      by_cases h : j = i
      · subst j
        rw [val,sign,mulVec_neg,face_self (axis_ne i),neg_neg]
      rw [out j hj h,face_fix (axis_dot (Ne.symm h))]

theorem generated (hM : Mᵀ * M = 1) : Generated M :=
  generate_on Finset.univ hM (by simp)

theorem even (P : Op ι → Prop) (one : P 1)
    (step : ∀ u v : Col ι, u ⬝ᵥ u ≠ 0 → v ⬝ᵥ v ≠ 0 →
      ∀ X, P X → P (face u * face v * X)) (hM : SO M) : P M := by
  have claim (X : Op ι) (gen : Generated X) :
      (X.det = 1 → P X) ∧ (X.det = -1 → ∀ v : Col ι, v ⬝ᵥ v ≠ 0 → P (face v * X)) := by
    induction gen with
    | one =>
      exact ⟨fun _ => one, fun h => by norm_num at h⟩
    | @step X u hu _ ih =>
      rw [det_mul,face_det hu]
      constructor
      · intro h
        apply ih.2 _ u hu
        linear_combination -h
      · intro h v hv
        rw [←Matrix.mul_assoc]
        exact step v u hv hu X (ih.1 (by linear_combination -h))
  exact (claim M (generated hM.1)).1 hM.2

end Escape
end CutOverlaps.PlaceSelect.Flags
end

/-! In dimension at least three it suffices to compare reflections
with coordinate reflections. Each comparison can use a common
nonisotropic normal perpendicular to both original normals. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Escape

variable {ι : Type*} [Fintype ι]

def comm (A B : Op ι) : Op ι := A * B * Aᵀ * Bᵀ

theorem flip_pair {u v a : Col ι} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (ha : a ⬝ᵥ a ≠ 0) (au : a ⬝ᵥ u = 0) (av : a ⬝ᵥ v = 0) :
    ∃ C B : Op ι, SO C ∧ SO B ∧ comm C B = face v * face u := by
  obtain ⟨w,hw,sg,pos⟩ := choose_sign hu hv
  have aw : a ⬝ᵥ w = 0 := by rcases sg with e|e <;> simp [e,av]
  have hf : (u-w) ⬝ᵥ a = 0 := by
    rw [dotProduct_comm,dotProduct_sub,au,aw,sub_zero]
  let C := face (u-w) * face a
  have c : SO C := face_SO pos ha
  have ct : C * Cᵀ = 1 := mul_eq_one_comm.mp c.1
  have ca : C *ᵥ a = -a := by
    dsimp only [C]
    rw [←mulVec_mulVec,face_self ha,mulVec_neg,face_fix hf]
  have cu : face (C *ᵥ u) = face v := by
    dsimp only [C]
    rw [←mulVec_mulVec,face_fix au,face_sub hu hw pos]
    rcases sg with e|e <;> simp only [e,face_neg]
  refine ⟨C,face u * face a,c,face_SO (hu.trans_ne one_ne_zero) ha,?_⟩
  rw [comm,←Matrix.mul_assoc C,face_commute c.1,cu,Matrix.mul_assoc (face v) C,
    face_commute c.1,ca,face_neg,←Matrix.mul_assoc,Matrix.mul_assoc _ C,ct,mul_one,
    transpose_mul,face_T,face_T,Matrix.mul_assoc,←Matrix.mul_assoc (face a),face_sq ha,one_mul]

theorem third (dim : 3 ≤ Fintype.card ι) (i j : ι) : ∃ k : ι, k ≠ i ∧ k ≠ j := by
  have h : ({i,j} : Finset ι).card < (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    have := Finset.card_insert_le i ({j} : Finset ι)
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨k, by simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk; exact hk⟩

theorem two_slots {u : Col ι} (dim : 3 ≤ Fintype.card ι) (hu : u ⬝ᵥ u ≠ 0) :
    ∃ i j : ι, i ≠ j ∧ u i ^ 2 + u j ^ 2 ≠ 0 := by
  by_contra! h
  have zero (i : ι) : u i ^ 2 = 0 := by
    obtain ⟨j,hj,_⟩ := third dim i i
    obtain ⟨k,ki,kj⟩ := third dim i j
    linear_combination (h j i hj + h k i ki - h k j kj) / 2
  exact hu (Finset.sum_eq_zero fun i _ => (pow_two (u i)).symm.trans (zero i))

theorem auxiliary {u : Col ι} (dim : 3 ≤ Fintype.card ι) (hu : u ⬝ᵥ u ≠ 0) :
    ∃ (k : ι) (a : Col ι), a ⬝ᵥ a ≠ 0 ∧ a ⬝ᵥ u = 0 ∧ a ⬝ᵥ axis k = 0 := by
  obtain ⟨i,j,ij,pos⟩ := two_slots dim hu
  obtain ⟨k,ki,kj⟩ := third dim i j
  refine ⟨k,u i • axis j - u j • axis i,?_,?_,?_⟩
  · rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_sub,
      dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
      axis_self,axis_self,axis_dot ij,axis_dot ij.symm]
    simp only [smul_eq_mul]
    convert pos using 1
    ring
  · rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    simp [axis,mul_comm]
  · rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,axis_dot ki.symm,axis_dot kj.symm,
      smul_zero,smul_zero,sub_zero]

theorem perfect (dim : 3 ≤ Fintype.card ι) (P : Op ι → Prop) (one : P 1)
    (mul : ∀ {M N}, P M → P N → P (M * N))
    (all : ∀ {A B}, SO A → SO B → P (comm A B)) {X : Op ι} (hX : SO X) : P X := by
  have flip {u v a : Col ι} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
      (ha : a ⬝ᵥ a ≠ 0) (au : a ⬝ᵥ u = 0) (av : a ⬝ᵥ v = 0) : P (face v * face u) := by
    obtain ⟨C,B,c,b,e⟩ := flip_pair hu hv ha au av
    exact e ▸ all c b
  apply even P one _ hX
  intro u v hu hv M hM
  apply mul _ hM
  obtain ⟨x,hx,ex⟩ := face_normalize hu
  obtain ⟨y,hy,ey⟩ := face_normalize hv
  obtain ⟨i,a,ha,ax,ai⟩ := auxiliary dim (hx.trans_ne one_ne_zero)
  obtain ⟨j,b,hb,by',bj⟩ := auxiliary dim (hy.trans_ne one_ne_zero)
  obtain ⟨k,ki,kj⟩ := third dim i j
  have h := mul (mul (flip (axis_self i) hx ha ai ax)
    (flip (axis_self j) (axis_self i) (axis_ne k) (axis_dot kj) (axis_dot ki)))
    (flip hy (axis_self j) hb by' bj)
  rwa [Matrix.mul_assoc (face x) (face (axis i)),←Matrix.mul_assoc (face (axis i)),face_sq (axis_ne i),one_mul,
    Matrix.mul_assoc,←Matrix.mul_assoc (face (axis j)),face_sq (axis_ne j),one_mul,ex,ey] at h

end Escape
end CutOverlaps.PlaceSelect.Flags
end

/-! A rational path needs to be regular at two marked points.
All exceptional points away from them can be discarded at once. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Escape

variable {ι : Type*} [Fintype ι]

open Filter Polynomial

def marked : Filter ℂ := cofinite ⊔ pure 0 ⊔ pure 1

theorem endpoints {p : ℂ → Prop} :
    (∀ᶠ z in marked, p z) ↔ ((∀ᶠ z in cofinite, p z) ∧ p 0) ∧ p 1 := by
  simp [marked,Filter.eventually_sup]

def Regular (f : ℂ → ℂ) : Prop :=
  ∃ p q : Polynomial ℂ, ∀ᶠ z in marked, q.eval z ≠ 0 ∧ f z = p.eval z / q.eval z

namespace Regular

theorem const (x : ℂ) : Regular (fun _ => x) :=
  ⟨C x,1,Eventually.of_forall (by simp)⟩

theorem arg : Regular (fun z => z) :=
  ⟨X,1,Eventually.of_forall (by simp)⟩

variable {f g : ℂ → ℂ}

theorem add (hf : Regular f) (hg : Regular g) : Regular (fun z => f z + g z) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p*s+q*r,q*s,?_⟩
  filter_upwards [hp,hr] with z h k
  rw [eval_add,eval_mul,eval_mul,eval_mul,h.2,k.2]
  exact ⟨mul_ne_zero h.1 k.1, by rw [div_add_div _ _ h.1 k.1]⟩

theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun z => f z * g z) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p*r,q*s,?_⟩
  filter_upwards [hp,hr] with z h k
  rw [eval_mul,eval_mul,h.2,k.2,div_mul_div_comm]
  exact ⟨mul_ne_zero h.1 k.1,rfl⟩

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun z => f z - g z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem sum {J : Type*} (s : Finset J) {a : J → ℂ → ℂ}
    (h : ∀ i, Regular (a i)) : Regular (fun z => ∑ i ∈ s, a i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

theorem large (hf : Regular f) {z : ℂ} (hz : z = 0 ∨ z = 1) (hne : f z ≠ 0) :
    ∀ᶠ w in cofinite, f w ≠ 0 := by
  obtain ⟨p,q,hp⟩ := hf
  rw [endpoints] at hp
  have e : f z = p.eval z / q.eval z := by
    rcases hz with rfl|rfl
    · exact hp.1.2.2
    · exact hp.2.2
  have np : p ≠ 0 := by
    rintro rfl
    rw [e,eval_zero,zero_div] at hne
    exact hne rfl
  filter_upwards [hp.1.1,(finite_setOf_isRoot np).eventually_cofinite_notMem] with w h k
  rw [h.2]
  exact div_ne_zero k h.1

theorem inv (hf : Regular f) (h₀ : f 0 ≠ 0) (h₁ : f 1 ≠ 0) :
    Regular (fun z => (f z)⁻¹) := by
  have n : ∀ᶠ z in marked, f z ≠ 0 :=
    endpoints.mpr ⟨⟨hf.large (Or.inl rfl) h₀,h₀⟩,h₁⟩
  obtain ⟨p,q,hp⟩ := hf
  refine ⟨q,p,?_⟩
  filter_upwards [hp,n] with z h k
  rw [h.2,inv_div]
  exact ⟨fun e => k (by rw [h.2,e,zero_div]),rfl⟩

theorem poly {J : Type*} {x : ℂ → J → ℂ} (p : MvPolynomial J ℂ)
    (h : ∀ i, Regular (fun z => x z i)) :
    Regular (fun z => MvPolynomial.eval (x z) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using const a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (h i)

end Regular

end Escape
end CutOverlaps.PlaceSelect.Flags
end

/-! Reflection pairs have rational paths starting at the identity.
Products of the paths allow simultaneous polynomial tests on SO. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Escape

variable {ι : Type*} [Fintype ι]

open Filter

def Path (X Y : Op ι) : Prop :=
  ∃ f : ℂ → Op ι, f 0 = X ∧ f 1 = Y ∧ (∀ᶠ z in cofinite, SO (f z)) ∧
    ∀ i j, Regular (fun z => f z i j)

theorem fixed {X : Op ι} (h : SO X) : Path X X :=
  ⟨fun _ => X,rfl,rfl,Eventually.of_forall (fun _ => h),fun _ _ => Regular.const _⟩

theorem Path.mul {X Y X' Y' : Op ι} (f : Path X Y) (g : Path X' Y') :
    Path (X*X') (Y*Y') := by
  obtain ⟨f,a,b,hf,r⟩ := f
  obtain ⟨g,c,d,hg,s⟩ := g
  refine ⟨fun z => f z * g z,congrArg₂ (· * ·) a c,congrArg₂ (· * ·) b d,?_,?_⟩
  · filter_upwards [hf,hg] with z x y
    exact x.mul y
  intro i j
  simp only [mul_apply]
  exact Regular.sum _ fun k => (r i k).mul (s k j)

theorem path_pair {u v : Col ι} (hu : u ⬝ᵥ u ≠ 0) (hv : v ⬝ᵥ v ≠ 0) :
    Path 1 (face u * face v) := by
  let a : ℂ → Col ι := fun z => (1-z) • v + z • u
  have a₀ : a 0 = v := by simp [a]
  have a₁ : a 1 = u := by simp [a]
  have r (i : ι) : Regular (fun z => a z i) :=
    (((Regular.const 1).sub Regular.arg).mul (Regular.const (v i))).add
      (Regular.arg.mul (Regular.const (u i)))
  have q : Regular (fun z => a z ⬝ᵥ a z) := Regular.sum _ (fun i => (r i).mul (r i))
  have q₀ : a 0 ⬝ᵥ a 0 ≠ 0 := a₀.symm ▸ hv
  have q₁ : a 1 ⬝ᵥ a 1 ≠ 0 := a₁.symm ▸ hu
  have d := (Regular.const 2).mul (q.inv q₀ q₁)
  have e (i j : ι) : Regular (fun z => face (a z) i j) := by
    simp only [face,sub_apply,smul_apply,smul_eq_mul,vecMulVec_apply,div_eq_mul_inv]
    exact (Regular.const _).sub (d.mul ((r i).mul (r j)))
  refine ⟨fun z => face (a z) * face v,?_,?_,?_,?_⟩
  · simp only [a₀,face_sq hv]
  · simp only [a₁]
  · filter_upwards [q.large (Or.inl rfl) q₀] with z h
    exact face_SO h hv
  intro i j
  simp only [mul_apply]
  exact Regular.sum _ fun k => (e i k).mul (Regular.const _)

theorem connected {X Y : Op ι} (hx : SO X) (hy : SO Y) : Path X Y := by
  have h : SO (Xᵀ * Y) :=
    SO.mul ⟨by rw [transpose_transpose]; exact mul_eq_one_comm.mp hx.1,
      by rw [det_transpose,hx.2]⟩ hy
  have p : Path 1 (Xᵀ * Y) := by
    apply even (Path 1) (fixed SO.one) _ h
    intro u v hu hv N hN
    simpa only [one_mul] using (path_pair hu hv).mul hN
  simpa only [mul_one,←Matrix.mul_assoc,mul_eq_one_comm.mp hx.1,one_mul] using (fixed hx).mul p

abbrev Test (ι : Type*) := MvPolynomial (ι × ι) ℂ

theorem simultaneous {J : Type*} (p : J → Test ι)
    (h : ∀ i, ∃ M : Op ι, SO M ∧ evalP (p i) M ≠ 0) (s : Finset J) :
    ∃ M : Op ι, SO M ∧ ∀ j ∈ s, evalP (p j) M ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,SO.one,by simp⟩
  | insert i s _ ih =>
    obtain ⟨X,x,e⟩ := ih
    obtain ⟨Y,y,d⟩ := h i
    obtain ⟨f,rfl,rfl,hf,r⟩ := connected x y
    have reg (j : J) : Regular (fun z => evalP (p j) (f z)) :=
      Regular.poly (x := fun z (a : ι × ι) => f z a.1 a.2) (p j) (fun a => r _ _)
    have many : ∀ᶠ z in cofinite, ∀ j ∈ s, evalP (p j) (f z) ≠ 0 :=
      (eventually_all_finite s.finite_toSet).mpr fun j hj =>
        (reg j).large (Or.inl rfl) (e j hj)
    obtain ⟨z,hz,dz,ez⟩ := (hf.and (((reg i).large (Or.inr rfl) d).and many)).exists
    refine ⟨f z,hz,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact dz
    exact ez j hj

end Escape
end CutOverlaps.PlaceSelect.Flags
end

/-! Right translations preserve bounded total degree. We work on
the whole matrix space, so the inverse is literal polynomial equality. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Escape

variable {ι : Type*} [Fintype ι]

open MvPolynomial

theorem substitute {σ τ : Type*} (p : MvPolynomial σ ℂ) (a : σ → MvPolynomial τ ℂ)
    (h : ∀ i, (a i).totalDegree ≤ 1) :
    (aeval a p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [aeval_monomial,algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add,Finsupp.prod]
  refine (totalDegree_finset_prod ..).trans (le_trans ?_ (le_totalDegree hs))
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (s i) (h i))

theorem substitute_eval {σ τ : Type*} (p : MvPolynomial σ ℂ) (a : σ → MvPolynomial τ ℂ)
    (x : τ → ℂ) : eval x (aeval a p) = eval (fun i => eval x (a i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,algebraMap_eq,eval_C,eval_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,aeval_X,eval_X,hp]

def right (B : Op ι) (i : ι × ι) : Test ι := ∑ k, X (i.1,k) * C (B k i.2)

theorem right_deg (B : Op ι) (i : ι × ι) : (right B i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro k _
  exact (totalDegree_mul ..).trans (by simp)

theorem right_eval (B : Op ι) (p : Test ι) (A : Op ι) :
    evalP (aeval (right B) p) A = evalP p (A * B) := by
  simp only [evalP,substitute_eval,right,map_sum,map_mul,eval_X,eval_C,mul_apply]

omit [Fintype ι] in
theorem eval_ext {p q : Test ι} (h : ∀ A, evalP p A = evalP q A) : p = q := by
  apply MvPolynomial.funext
  intro a
  simpa only [evalP,Matrix.of_apply] using h (Matrix.of fun i j => a (i,j))

abbrev Bound (ι : Type*) (t : ℕ) := restrictTotalDegree (ι × ι) ℂ t

def shift (t : ℕ) (B : Op ι) : Bound ι t →ₗ[ℂ] Bound ι t :=
  (aeval (R := ℂ) (right B)).toLinearMap.restrict fun p hp =>
    (mem_restrictTotalDegree _ t _).mpr
      ((substitute p _ (right_deg B)).trans ((mem_restrictTotalDegree _ t _).mp hp))

theorem shift_eval {t : ℕ} (B : Op ι) (p : Bound ι t) (A : Op ι) :
    evalP (shift t B p).val A = evalP p.val (A * B) := right_eval B p.val A

theorem shift_inj {t : ℕ} {B : Op ι} (hB : SO B) : Function.Injective (shift t B) := by
  intro p q eq
  apply Subtype.ext
  apply eval_ext
  intro A
  have ht := congrArg (fun z : Bound ι t => evalP z.val (A * Bᵀ)) eq
  simpa only [shift_eval,Matrix.mul_assoc,hB.1,mul_one] using ht

end Escape
end CutOverlaps.PlaceSelect.Flags
end

/-! Stabilization at multiples of a prescribed length. Annihilators
of evaluations have minimal dimension there, hence all right shifts
by a word induce surjections between the relevant annihilators. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Escape

variable {ι : Type*} [Fintype ι]

open Module

def zeroOn (t : ℕ) (S : Set (Op ι)) : Submodule ℂ (Bound ι t) where
  carrier := {p | ∀ X ∈ S, evalP p.val X = 0}
  add_mem' := by
    intro p q hp hq X hx
    change evalP (p.val + q.val) X = 0
    rw [evalP,map_add]
    change evalP _ X + evalP _ X = 0
    rw [hp X hx,hq X hx,add_zero]
  zero_mem' := by
    intro X _
    change evalP 0 X = 0
    rw [evalP,map_zero]
  smul_mem' := by
    intro c p hp X hx
    change MvPolynomial.aeval (fun ij : ι × ι => X ij.1 ij.2) (c • p.val) = 0
    rw [map_smul, MvPolynomial.aeval_eq_eval]
    change c • evalP _ X = 0
    rw [hp X hx,smul_zero]

theorem shift_rank {t : ℕ} {B : Op ι} (h : SO B) (S : Set (Op ι)) :
    finrank ℂ ((zeroOn t S).map (shift t B)) = finrank ℂ (zeroOn t S) := by
  let f := (shift t B).domRestrict (zeroOn t S)
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (shift_inj h e)
  rw [show (zeroOn t S).map (shift t B) = LinearMap.range f from
    (LinearMap.range_domRestrict ..).symm]
  exact LinearMap.finrank_range_of_inj inj

/-- Words are specified by matrix and spelling length. The same
matrix can occur in several lengths. -/
structure Graded (D : ℕ → Set (Op ι)) (g : ℕ) : Prop where
  special : ∀ {j X}, X ∈ D j → SO X
  lengths : ∀ {j X}, X ∈ D j → g ∣ j
  append : ∀ {j k X Y}, X ∈ D j → Y ∈ D k → X * Y ∈ D (j+k)
  padding : ∃ L : ℕ, ∀ n ≥ L, g ∣ n → (D n).Nonempty

namespace Graded

variable {D : ℕ → Set (Op ι)} {g t n : ℕ} (h : Graded D g)
include h

theorem decreases {j : ℕ} {B : Op ι} (b : B ∈ D j) :
    (zeroOn t (D (n+j))).map (shift t B) ≤ zeroOn t (D n) := by
  rintro _ ⟨p,hp,rfl⟩ X x
  rw [shift_eval]
  exact hp _ (h.append x b)

theorem rank_le {j : ℕ} {B : Op ι} (b : B ∈ D j) :
    finrank ℂ (zeroOn t (D (n+j))) ≤ finrank ℂ (zeroOn t (D n)) := by
  rw [←shift_rank (h.special b)]
  exact Submodule.finrank_mono (h.decreases b)

theorem minimum (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, g ∣ n → (D n).Nonempty ∧
      ∀ k, g ∣ k → finrank ℂ (zeroOn t (D n)) ≤ finrank ℂ (zeroOn t (D k)) := by
  let s : Set ℕ := {a | ∃ k, g ∣ k ∧ finrank ℂ (zeroOn t (D k)) = a}
  have s0 : s.Nonempty := ⟨_,0,dvd_zero _,rfl⟩
  obtain ⟨k,hk,e⟩ := Nat.sInf_mem s0
  obtain ⟨L,l⟩ := h.padding
  refine ⟨k+L,?_⟩
  intro n hn gn
  obtain ⟨B,b⟩ := l (n-k) (by omega) (Nat.dvd_sub gn hk)
  have base := h.rank_le (n := k) (t := t) b
  rw [Nat.add_sub_of_le (by omega : k ≤ n),e] at base
  exact ⟨l n (by omega) gn,fun i gi => base.trans (Nat.sInf_le
    (show finrank ℂ (zeroOn t (D i)) ∈ s from ⟨i,gi,rfl⟩))⟩

theorem equal_length (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, g ∣ n → (D n).Nonempty ∧
    ∀ {j A B}, A ∈ D j → B ∈ D j →
      ∀ p ∈ zeroOn t (D n), ∀ X ∈ D n, evalP p.val (X * (A * Bᵀ)) = 0 := by
  obtain ⟨N,m⟩ := h.minimum t
  refine ⟨N,?_⟩
  intro n hn gn
  obtain ⟨pos,minimal⟩ := m n hn gn
  refine ⟨pos,?_⟩
  intro j A B a b p hp X x
  have eq : (zeroOn t (D (n+j))).map (shift t B) = zeroOn t (D n) := by
    apply Submodule.eq_of_le_of_finrank_eq (h.decreases b)
    rw [shift_rank (h.special b)]
    exact le_antisymm (h.rank_le b) (minimal _ (dvd_add gn (h.lengths b)))
  rw [←eq] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  rw [shift_eval,Matrix.mul_assoc,Matrix.mul_assoc,(h.special b).1,mul_one]
  exact hq _ (h.append x a)

end Graded

end Escape
end CutOverlaps.PlaceSelect.Flags
end

/-! Polynomial parametrizations of matrices, including commutators.
All products are taken in the original order. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Escape

variable {ι : Type*} [Fintype ι]

open MvPolynomial

omit [Fintype ι] in
def Param (F : Op ι → Op ι) : Prop :=
  ∀ i j, ∃ p : Test ι, ∀ A, evalP p A = F A i j

namespace Param
variable {F G : Op ι → Op ι}

omit [Fintype ι] in
theorem const (M : Op ι) : Param (fun _ => M) :=
  fun i j => ⟨C (M i j),fun _ => eval_C _⟩

omit [Fintype ι] in
theorem id : Param (fun A : Op ι => A) :=
  fun i j => ⟨X (i,j),fun _ => eval_X _⟩

omit [Fintype ι] in
theorem transpose (h : Param F) : Param (fun A => (F A)ᵀ) :=
  fun i j => h j i

theorem mul (f : Param F) (g : Param G) : Param (fun A => F A * G A) := by
  intro i j
  choose p hp using (fun k => f i k)
  choose q hq using (fun k => g k j)
  refine ⟨∑ k, p k * q k,?_⟩
  intro A
  simp only [mul_apply,evalP,map_sum,map_mul]
  exact Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) (hp k A) (hq k A)

theorem comm (f : Param F) (g : Param G) : Param (fun A => Escape.comm (F A) (G A)) :=
  ((f.mul g).mul f.transpose).mul g.transpose

omit [Fintype ι] in
theorem test (f : Param F) (p : Test ι) : ∃ q : Test ι, ∀ A, evalP q A = evalP p (F A) := by
  choose c hc using f
  refine ⟨aeval (fun i : ι × ι => c i.1 i.2) p,?_⟩
  intro A
  rw [evalP,substitute_eval,evalP]
  congr 2
  funext i
  exact hc _ _ _
end Param

def ZDense (D : ℕ → Set (Op ι)) : Prop :=
  ∀ p : Test ι, (∀ n, ∀ A ∈ D n, evalP p A = 0) → ∀ X, SO X → evalP p X = 0

theorem ZDense.transfer {D : ℕ → Set (Op ι)} (d : ZDense D)
    {F : Op ι → Op ι} (h : Param F) (p : Test ι)
    (z : ∀ n, ∀ A ∈ D n, evalP p (F A) = 0) :
    ∀ X, SO X → evalP p (F X) = 0 := by
  obtain ⟨q,e⟩ := h.test p
  intro X x
  rw [←e]
  exact d q (fun n A a => (e _).trans (z n A a)) X x

def Stabilizes {t : ℕ} (V : Set (Op ι)) (B : Op ι) : Prop :=
  ∀ p ∈ zeroOn t V, ∀ X ∈ V, evalP p.val (X * B) = 0

theorem stable_mul {t : ℕ} {V : Set (Op ι)} {A B : Op ι}
    (a : Stabilizes (t := t) V A) (b : Stabilizes (t := t) V B) :
    Stabilizes (t := t) V (A * B) := by
  intro p hp X x
  have e : shift t B p ∈ zeroOn t V := by
    intro Y y
    rw [shift_eval]
    exact b _ hp Y y
  have h := a _ e X x
  rwa [shift_eval,Matrix.mul_assoc] at h

theorem Graded.stable {D : ℕ → Set (Op ι)} {g : ℕ} (h : Graded D g)
    (d : ZDense D) (dim : 3 ≤ Fintype.card ι) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, g ∣ n → (D n).Nonempty ∧
      ∀ X : Op ι, SO X → Stabilizes (t := t) (D n) X := by
  obtain ⟨N,good⟩ := h.equal_length t
  refine ⟨N,?_⟩
  intro n hn gn
  obtain ⟨pos,swap⟩ := good n hn gn
  refine ⟨pos,?_⟩
  intro M m
  refine perfect dim (Stabilizes (t := t) (D n)) ?_ (fun x y => stable_mul x y) ?_ m
  · intro p hp X x
    rw [mul_one]
    exact hp X x
  intro A B a b p hp X x
  apply d.transfer ((Param.const X).mul (Param.id.comm (Param.const B))) p.val _ A a
  intro i U u
  apply d.transfer ((Param.const X).mul ((Param.const U).comm Param.id)) p.val _ B b
  intro j V v
  have vu : V*U ∈ D (i+j) := by rw [add_comm]; exact h.append v u
  have test := swap (h.append u v) vu _ hp X x
  simp only [comm,transpose_mul,Matrix.mul_assoc] at test ⊢
  exact test

theorem Graded.full {D : ℕ → Set (Op ι)} {g : ℕ} (h : Graded D g)
    (d : ZDense D) (dim : 3 ≤ Fintype.card ι) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, g ∣ n → ∀ p : Test ι, p.totalDegree ≤ t →
      (∀ X ∈ D n, evalP p X = 0) → ∀ X, SO X → evalP p X = 0 := by
  obtain ⟨N,good⟩ := h.stable d dim t
  refine ⟨N,?_⟩
  intro n hn gn p hp hz X x
  obtain ⟨⟨A,a⟩,stab⟩ := good n hn gn
  have sa := h.special a
  have at' : SO Aᵀ := ⟨by rw [transpose_transpose]; exact mul_eq_one_comm.mp sa.1,
    by rw [det_transpose,sa.2]⟩
  have r := stab _ (at'.mul x) ⟨p,(mem_restrictTotalDegree _ t _).mpr hp⟩ hz A a
  simpa only [←Matrix.mul_assoc,mul_eq_one_comm.mp sa.1,one_mul] using r

end Escape
end CutOverlaps.PlaceSelect.Flags
end

/-! Polynomial escape with uniform thresholds in one and two
matrix variables. The only density input is at unrestricted lengths. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Escape

variable {ι : Type*} [Fintype ι]

open MvPolynomial

def evalPair (p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ) (X Y : Op ι) : ℂ :=
  eval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2)) p

theorem Graded.pair {D : ℕ → Set (Op ι)} {g : ℕ} (h : Graded D g)
    (d : ZDense D) (dim : 3 ≤ Fintype.card ι) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, g ∣ n → ∀ p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ,
      p.totalDegree ≤ t → ∀ X Y, SO X → SO Y → evalPair p X Y ≠ 0 →
        ∃ A ∈ D n, ∃ B ∈ D n, evalPair p A B ≠ 0 := by
  obtain ⟨N,good⟩ := h.full d dim t
  refine ⟨N,?_⟩
  intro n hn gn p ht X Y x y ne
  by_contra! bad
  apply ne
  have fill (a : ((ι × ι) ⊕ (ι × ι)) → Test ι) (deg : ∀ i, (a i).totalDegree ≤ 1) :
      ∀ M, SO M → (∀ B ∈ D n, evalP (aeval a p) B = 0) → evalP (aeval a p) M = 0 :=
    fun M m z => good n hn gn _ ((substitute p a deg).trans ht) z M m
  let l := Sum.elim (fun ij : ι × ι => (MvPolynomial.X ij : Test ι)) (fun ij : ι × ι => C (Y ij.1 ij.2))
  have el (M : Op ι) : evalP (aeval l p) M = evalPair p M Y := by
    rw [evalP,substitute_eval,evalPair]
    congr 2
    funext i
    cases i <;> simp [l]
  rw [←el]
  apply fill l (by intro i; cases i <;> simp [l]) _ x
  intro A a
  let r := Sum.elim (fun ij : ι × ι => (C (A ij.1 ij.2) : Test ι)) MvPolynomial.X
  have er (M : Op ι) : evalP (aeval r p) M = evalPair p A M := by
    rw [evalP,substitute_eval,evalPair]
    congr 2
    funext i
    cases i <;> simp [r]
  rw [el,←er]
  exact fill r (by intro i; cases i <;> simp [r]) _ y (fun B b => (er _).trans (bad A a B b))

theorem Graded.avoid {D : ℕ → Set (Op ι)} {g : ℕ} (h : Graded D g)
    (d : ZDense D) (dim : 3 ≤ Fintype.card ι) (t r : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, g ∣ n → ∀ p : Fin r → Test ι,
      (∀ j, (p j).totalDegree ≤ t) →
      (∀ j, ∃ M : Op ι, SO M ∧ evalP (p j) M ≠ 0) →
      ∃ A ∈ D n, ∀ j, evalP (p j) A ≠ 0 := by
  obtain ⟨N,good⟩ := h.full d dim (r*t)
  refine ⟨N,?_⟩
  intro n hn gn p ht ne
  obtain ⟨M,m,a⟩ := simultaneous p ne Finset.univ
  have nz : evalP (∏ j, p j) M ≠ 0 := by
    rw [evalP,map_prod,Finset.prod_ne_zero_iff]
    exact a
  have deg : (∏ j, p j).totalDegree ≤ r*t := by
    refine (totalDegree_finset_prod ..).trans ?_
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun j _ => ht j)
  by_contra! bad
  apply nz
  apply good n hn gn _ deg _ M m
  intro A w
  obtain ⟨j,hj⟩ := bad A w
  rw [evalP,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

variable {A : Type*}

def oriented (f : A → Op ι) (n : ℕ) : Set (Op ι) :=
  {X | 2 ∣ n ∧ SO X ∧ ∃ w : List A, w.length = n ∧ read f w = X}

theorem orth_square {M : Op ι} (h : Mᵀ * M = 1) : SO (M^2) := by
  constructor
  · rw [pow_two,transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Mᵀ M M,h,one_mul,h]
  · have d := congrArg Matrix.det h
    rw [det_mul,det_transpose,det_one] at d
    rw [pow_two,det_mul,d]

theorem orth_power {M : Op ι} (h : SO M) (k : ℕ) : SO (M^k) := by
  induction k with
  | zero => rw [pow_zero]; exact SO.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem oriented_graded [Nonempty A] {f : A → Op ι}
    (h : ∀ a, (f a)ᵀ * f a = 1) : Graded (oriented f) 2 := by
  refine ⟨fun x => x.2.1,fun x => x.1,?_,0,?_⟩
  · rintro j k X Y ⟨gj,x,u,ul,rfl⟩ ⟨gk,y,v,vl,rfl⟩
    exact ⟨dvd_add gj gk,x.mul y,u++v,by rw [List.length_append,ul,vl],read_append ..⟩
  rintro n _ ⟨k,rfl⟩
  let a := Classical.arbitrary A
  refine ⟨(f a ^ 2)^k,dvd_mul_right _ _,orth_power (orth_square (h a)) k,
    List.replicate (2*k) a,List.length_replicate,?_⟩
  simp [read,pow_mul]

theorem dense [Nonempty A] {f : A → Op ι} (dim : 3 ≤ Fintype.card ι)
    (h : ∀ a, (f a)ᵀ * f a = 1) (d : ZDense (oriented f)) : Dense f 2 := by
  intro t r
  obtain ⟨N,good⟩ := (oriented_graded h).avoid d dim t r
  refine ⟨N,?_⟩
  intro n hn gn p deg ne
  obtain ⟨_,⟨_,x,w,l,rfl⟩,a⟩ := good n hn gn p deg ne
  exact ⟨w,l,x,a⟩

end Escape
end CutOverlaps.PlaceSelect.Flags
end
