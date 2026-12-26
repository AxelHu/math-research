import CutOverlaps.PlaceSelectBasic
import CutOverlaps.PlaceSelectFieldFinal
import CutOverlaps.PlaceSelectFinal
import CutOverlaps.PlaceSelectFrame
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Group

/-! Projective Zariski density over the indicated algebraic closure, tested by polynomials on the affine cone. Only the values on invertible matrices are required. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil

abbrev Pair := Fin 2 × Fin 2
abbrev Square (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev Poly (K : Type*) [CommSemiring K] := MvPolynomial Pair K

variable {K : Type*} [Field K]
open MvPolynomial

def point (M : Square K) (c : Pair) := M c.1 c.2

def Dense (s : Set (Square K)) : Prop :=
  ∀ p : Poly K, (∀ M ∈ s, ∀ t : K, eval (point (t • M)) p = 0) →
    ∀ Y : Square K, Y.det ≠ 0 → eval (point Y) p = 0

def determinant (K : Type*) [Field K] : Poly K :=
  X (0,0) * X (1,1) - X (0,1) * X (1,0)

theorem eval_determinant (M : Square K) :
    eval (point M) (determinant K) = M.det := by
  simp [determinant,point,Matrix.det_fin_two]

theorem determinant_ne : determinant K ≠ 0 := by
  intro eq
  have h := eval_determinant (1 : Square K)
  rw [eq,map_zero,det_one] at h
  exact zero_ne_one h

theorem Dense.zero [Infinite K] {s : Set (Square K)} (h : Dense s)
    (p : Poly K) (vanish : ∀ M ∈ s, ∀ t : K, eval (point (t • M)) p = 0) :
    p = 0 := by
  have hp : p * determinant K = 0 := by
    apply MvPolynomial.funext
    intro a
    let Y : Square K := Matrix.of fun i j => a (i,j)
    change eval (point Y) _ = eval (point Y) _
    rw [map_zero,map_mul,eval_determinant]
    exact mul_eq_zero.mpr (or_iff_not_imp_right.mpr (h p vanish Y))
  exact (mul_eq_zero.mp hp).resolve_right determinant_ne

abbrev Test (K : Type*) [Field K] := Square K →ₗ[K] K

def linear (f : Test K) : Poly K :=
  ∑ c : Pair, C (f (single c.1 c.2 1)) * X c

theorem coordinates (M : Square K) :
    ∑ c : Pair, M c.1 c.2 • single c.1 c.2 (1:K) = M := by
  ext i j
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single (i,j)]
  · simp
  · rintro ⟨a,b⟩ _ ne
    by_cases u : a = i
    · subst a
      have hb : b ≠ j := fun e => ne (Prod.ext rfl e)
      simp [hb]
    simp [u]
  simp

theorem eval_linear (f : Test K) (M : Square K) :
    eval (point M) (linear f) = f M := by
  have h := congrArg f (coordinates M)
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  simpa only [linear,map_sum,map_mul,eval_C,eval_X,point,mul_comm] using h

theorem linear_ne {f : Test K} (hf : f ≠ 0) : linear f ≠ 0 := by
  intro zero
  apply hf
  ext M
  rw [← eval_linear,zero,map_zero,LinearMap.zero_apply]

theorem Dense.tests [Infinite K] {s : Set (Square K)} (h : Dense s)
    {I : Type*} [Fintype I] (f : I → Test K) (hf : ∀ i, f i ≠ 0) :
    ∃ M ∈ s, ∀ i, f i M ≠ 0 := by
  by_contra! fail
  have good : ∏ i, linear (f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => linear_ne (hf i)
  apply good
  refine h.zero _ (fun M hM t => ?_)
  obtain ⟨i,zero⟩ := fail M hM
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [eval_linear,map_smul,zero,smul_zero]

end CutOverlaps.PlaceSelect.Pencil
end

/-! Degree-four coordinates reduce every simultaneous test of four linear forms to one finite family of words. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil

abbrev Tensor := (Fin 4 → Pair) → ℂ

def fourth (M : Mat) : Tensor := fun t => ∏ i, point M (t i)

def test (f : Fin 4 → Form) : Tensor →ₗ[ℂ] ℂ where
  toFun Z := ∑ t, Z t * ∏ i, f i (single (t i).1 (t i).2 1)
  map_add' Z T := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c Z := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply]

theorem test_apply (f : Fin 4 → Form) (M : Mat) :
    test f (fourth M) = ∏ i, f i M := by
  have id (i) : f i M = ∑ c : Pair, point M c * f i (single c.1 c.2 1) := by
    have e := congrArg (f i) (coordinates M)
    simpa only [map_sum,map_smul,smul_eq_mul,point] using e.symm
  simp_rw [id]
  rw [Fintype.prod_sum]
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,fourth,Finset.prod_mul_distrib]

def fourthSpan (s : Set Mat) := Submodule.span ℂ (fourth '' s)

def Escapes (s : Set Mat) : Prop :=
  ∀ f : Fin 4 → Form, (∀ i, f i ≠ 0) → ∃ X ∈ s, ∀ i, f i X ≠ 0

theorem Dense.escapes {s : Set Mat} (h : Dense s) : Escapes s :=
  fun f hf => h.tests f hf

theorem transfer {s : Set Mat} {M : Mat} (f : Fin 4 → Form) (mem : fourth M ∈ fourthSpan s)
    (live : ∀ i, f i M ≠ 0) : ∃ X ∈ s, ∀ i, f i X ≠ 0 := by
  by_contra! bad
  have sub : fourthSpan s ≤ LinearMap.ker (test f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,hx,rfl⟩
    obtain ⟨i,e⟩ := bad X hx
    rw [SetLike.mem_coe,LinearMap.mem_ker,test_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) e
  have v := LinearMap.mem_ker.mp (sub mem)
  rw [test_apply] at v
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => live i)) v

theorem finite_frame {s : Set Mat} (h : Escapes s) :
    ∃ E : Finset Mat, (↑E : Set Mat) ⊆ s ∧ Frame E := by
  have finite : (fourthSpan s).FG := (Submodule.fg_iff_finiteDimensional _).mpr inferInstance
  obtain ⟨F,sub,span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp finite
  choose get mem same using fun t : F => sub t.property
  let E := Finset.univ.image get
  have inc : (↑E : Set Mat) ⊆ s := by
    intro X hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    exact mem t
  have covers : fourthSpan s ≤ fourthSpan ↑E := by
    unfold fourthSpan
    rw [span]
    apply Submodule.span_mono
    intro t ht
    exact ⟨_,Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_univ _,rfl⟩,same ⟨t,ht⟩⟩
  refine ⟨E,inc,fun f hf => ?_⟩
  obtain ⟨M,hm,v⟩ := h f hf
  exact transfer f (covers (Submodule.subset_span ⟨M,hm,rfl⟩)) v

end CutOverlaps.PlaceSelect.Pencil
end

/-! Finite escape in degree four is sufficient for the weighted selection theorem. The connectors can be chosen among nonempty words in the original alphabet. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil

variable {G : Finset Mat}

theorem frame_extension (h : Escapes (positive G : Set Mat)) :
    ∃ D : Finset Mat, G ⊆ D ∧ (↑D : Set Mat) ⊆ positive G ∧ Frame D := by
  obtain ⟨E,sub,fr⟩ := finite_frame h
  refine ⟨G ∪ E,Finset.subset_union_left,?_,fr.mono Finset.subset_union_right⟩
  intro X hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Subsemigroup.subset_closure h
  exact sub h

theorem positive_spelling {X : Mat} (h : X ∈ positive G) :
    ∃ l : List Mat, l ≠ [] ∧ (∀ Y ∈ l, Y ∈ G) ∧ l.prod = X := by
  induction h using Subsemigroup.closure_induction with
  | mem X hx => exact ⟨[X],by simp,by simpa using hx,by simp⟩
  | mul X Y _ _ left right =>
    obtain ⟨a,na,sub,rfl⟩ := left
    obtain ⟨b,_,inc,rfl⟩ := right
    refine ⟨a++b,by simp [na],?_,List.prod_append⟩
    intro Z hz
    exact (List.mem_append.mp hz).elim (sub Z) (inc Z)

theorem select (ok : ∀ X ∈ G, Signed X) (dense : Dense (positive G : Set Mat)) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ H : Finset (List Mat),
      (∀ l ∈ H, l ≠ [] ∧ ∀ Y ∈ l, Y ∈ G) ∧
      ∀ {ι : Type} (n : ℕ) (X : ι → Mat) (U : Finset ι) (w : ι → ℝ),
        (∀ i ∈ U, Short G n (X i)) → Set.InjOn X ↑U → (∀ i ∈ U, 0 ≤ w i) →
        ∃ E ⊆ U, ∃ l ∈ H,
          c * (∑ i ∈ U, w i) ≤ ((n:ℝ)+1)^k * (∑ i ∈ E, w i) ∧
          Free X E l.prod ∧
          (2 ≤ E.card → ∃ i j : ↥E, Independent (X i*l.prod) (X j*l.prod)) := by
  let T := Set.range (fun p : (↥G) × Fin 2 × Fin 2 => p.1.val p.2.1 p.2.2)
  let S := Subring.closure T
  have all : ∀ X ∈ G, Contains S X := fun X hx i j =>
    Subring.subset_closure ⟨(⟨X,hx⟩,i,j),rfl⟩
  obtain ⟨D,sub,inc,fr⟩ := frame_extension dense.escapes
  have signed : ∀ X ∈ D, Signed X := fun X h => Signed.word ok (pos_word (inc h))
  have pos : positive D ≤ positive G := Subsemigroup.closure_le.mpr inc
  obtain ⟨k,H,hH,run⟩ := solve ok (Places.closure T (finite_range _)) signed fr
    (Retains.of_subset sub)
  choose spell live uses eq using fun h : H => positive_spelling (pos (hH h h.property))
  refine ⟨k,((2:ℝ)^k)⁻¹,by positivity,Finset.univ.image spell,?_,?_⟩
  · intro l hl
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨live h,uses h⟩
  intro ι n X U w len inj nonneg
  let r : Sample G := ⟨ι,n,X,U,w,len,inj,nonneg⟩
  have allowed : r.Allowed D ↑S := by
    intro h _ i hi j hj _
    exact ((Contains.word all (r.short j hj).word).inv (r.signed ok j hj)).mul
      (Contains.word all (r.short i hi).word)
  obtain ⟨E,subE,h,hh,cost,free,sep⟩ := run r allowed
  let t : H := ⟨h,hh⟩
  refine ⟨E,subE,spell t,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_,?_,?_⟩
  · rw [inv_mul_le_iff₀ (by positivity),← mul_assoc,← mul_pow]
    exact cost
  · rw [eq t]
    exact free
  rw [eq t]
  exact sep

end CutOverlaps.PlaceSelect.Pencil
end

/-! Left multiplication preserves the span of degree-four coordinates. In finite dimension the corresponding containment also holds for the inverse. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil

def push (X : Mat) : Tensor →ₗ[ℂ] Tensor :=
  LinearMap.pi fun t : Fin 4 → Pair =>
    test fun i => (entry (t i).1 (t i).2).comp (sandwich X 1)

theorem push_fourth (X Y : Mat) : push X (fourth Y) = fourth (X*Y) := by
  funext t
  simp only [push,LinearMap.pi_apply,test_apply,LinearMap.comp_apply,
    sandwich,LinearMap.coe_mk,AddHom.coe_mk,mul_one,entry,fourth,point]

theorem on_span {s : Set Mat} {X : Mat} (ok : X.det ≠ 0)
    (h : ∀ M ∈ s, X*M ∈ s) :
    (fourthSpan s).map (push X) = fourthSpan s ∧
      (fourthSpan s).map (push X⁻¹) = fourthSpan s := by
  have sub : (fourthSpan s).map (push X) ≤ fourthSpan s := by
    unfold fourthSpan
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨M,hm,rfl⟩,rfl⟩
    exact ⟨_,h M hm,(push_fourth X M).symm⟩
  have eq : ((fourthSpan s).map (push X)).map (push X⁻¹) = fourthSpan s := by
    unfold fourthSpan
    rw [Submodule.map_span,Submodule.map_span,image_image,image_image]
    simp only [push_fourth,adj_assoc ok]
  have dim := Submodule.finrank_map_le (push X⁻¹) ((fourthSpan s).map (push X))
  rw [eq] at dim
  have same := Submodule.eq_of_le_of_finrank_le sub dim
  rw [same] at eq
  exact ⟨same,eq⟩

end CutOverlaps.PlaceSelect.Pencil
end

/-! The common group keeps track of word identities before taking any of the representations. Positive words, words with the identity, and the generated subgroup are distinguished. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type*} [Group G] {S D E : Finset G} {x y z : G}

abbrev pos (D : Finset G) := Subsemigroup.closure (↑D : Set G)
abbrev mon (D : Finset G) := Submonoid.closure (↑D : Set G)
abbrev grp (D : Finset G) := Subgroup.closure (↑D : Set G)

theorem mon_of_pos (hx : x ∈ pos D) : x ∈ mon D :=
  Subsemigroup.closure_le (S := (mon D).toSubsemigroup) |>.mpr
    (fun _ h => Submonoid.subset_closure h) hx

theorem grp_of_mon (hx : x ∈ mon D) : x ∈ grp D :=
  Submonoid.closure_le (S := (grp D).toSubmonoid) |>.mpr
    (fun _ h => Subgroup.subset_closure h) hx

theorem append (hx : x ∈ pos D) (hy : y ∈ mon D) : x*y ∈ pos D := by
  induction hy using Submonoid.closure_induction generalizing x with
  | mem y hy => exact mul_mem hx (Subsemigroup.subset_closure hy)
  | one => rwa [mul_one]
  | mul _ _ _ _ h k => rw [← mul_assoc]; exact k (h hx)

theorem pos_mono (h : ∀ d ∈ D, d ∈ pos S) : pos D ≤ pos S :=
  Subsemigroup.closure_le.mpr (fun _ hi => h _ hi)

theorem mon_mono (h : ∀ d ∈ D, d ∈ pos S) : mon D ≤ mon S :=
  Submonoid.closure_le.mpr (fun _ hi => mon_of_pos (h _ hi))

structure Carries (S D : Finset G) : Prop where
  sub : ∀ d ∈ D, d ∈ pos S
  conjugator : ∃ z ∈ mon S, ∀ x ∈ grp S, z*x*z⁻¹ ∈ grp D

def packed (D : Finset G) (x y : G) := (insert 1 D).image (fun d => x*d*y)

theorem packed_sub (left : x ∈ pos D) (right : y ∈ mon D) :
    ∀ t ∈ packed D x y, t ∈ pos D := by
  intro t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
  apply append _ right
  apply append left
  rcases Finset.mem_insert.mp hd with rfl | h
  · exact one_mem _
  exact Submonoid.subset_closure h

theorem packed_group (D : Finset G) (x y : G) :
    ∀ t ∈ grp D, x*t*x⁻¹ ∈ grp (packed D x y) := by
  have inc : ∀ d ∈ insert 1 D, x*d*y ∈ grp (packed D x y) :=
    fun d hd => Subgroup.subset_closure (Finset.mem_image_of_mem _ hd)
  intro t ht
  induction ht using Subgroup.closure_induction with
  | mem d hd =>
    have h := mul_mem (inc d (Finset.mem_insert_of_mem hd))
      (inv_mem (inc _ (Finset.mem_insert_self 1 D)))
    convert h using 1
    group
  | one => simp
  | mul _ _ _ _ a b =>
    convert mul_mem a b using 1
    group
  | inv _ _ a => simpa [mul_assoc] using inv_mem a

theorem Carries.packed (h : Carries S D) (left : x ∈ pos D) (right : y ∈ mon D) :
    Carries S (packed D x y) := by
  obtain ⟨z,word,keep⟩ := h.conjugator
  refine ⟨fun _ ht => pos_mono h.sub (packed_sub left right _ ht),
    x*z,mul_mem (mon_of_pos (pos_mono h.sub left)) word,?_⟩
  intro t ht
  convert packed_group D x y _ (keep t ht) using 1
  group

end CutOverlaps.PlaceSelect.Pencil
end

/-! Real signed lifts, projective equality and literal lists of letters. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil

abbrev RealMat := Square ℝ

def cast : RealMat →* Mat where
  toFun Y := Y.map Complex.ofReal
  map_one' := by
    ext i j
    simp [Matrix.one_apply]
    split <;> simp
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply,Fin.sum_univ_two]

def realPart (Y : Mat) : RealMat := Y.map Complex.re

theorem real_cast (Y : RealMat) : realPart (cast Y) = Y := by
  ext i j
  exact Complex.ofReal_re _

theorem cast_det (Y : RealMat) : (cast Y).det = (Y.det : ℂ) := by
  simp [cast,det_fin_two]

def RealSigned (X : RealMat) := X.det = 1 ∨ X.det = -1

theorem cast_signed (X : RealMat) : Signed (cast X) ↔ RealSigned X := by
  unfold Signed RealSigned
  rw [cast_det,← Complex.ofReal_one,← Complex.ofReal_neg,
    Complex.ofReal_inj,Complex.ofReal_inj]

def Equivalent (X Y : RealMat) := ∃ t : ℝ, t ≠ 0 ∧ X = t • Y

theorem normalized {X Y : RealMat} (hx : RealSigned X) (hy : RealSigned Y)
    (same : Equivalent X Y) : Same (cast X) (cast Y) := by
  obtain ⟨t,_,rfl⟩ := same
  have sq : t^2 = 1 := by
    unfold RealSigned at hx hy
    rw [det_smul,Fintype.card_fin] at hx
    rcases hy with h|h <;> rw [h] at hx <;>
      rcases hx with e|e <;> linarith only [e,sq_nonneg t]
  rcases sq_eq_one_iff.mp sq with h|h
  · exact .inl (by rw [h,one_smul])
  right
  rw [h,neg_smul,one_smul]
  ext i j
  exact Complex.ofReal_neg _

theorem different {X Y : Mat} (h : Independent X Y) : X ≠ Y := by
  rintro rfl
  obtain ⟨a,b,tr,det⟩ := roots X
  obtain ⟨x,hx,e⟩ := eig_iff.mp
    (show a^2-X.trace*a+X.det = 0 by rw [← tr,← det]; ring)
  exact h x hx a a e e

variable {D : Finset RealMat} {l : List Mat}

theorem decode (letters : ∀ M ∈ l, M ∈ D.image cast) :
    (∀ X ∈ l.map realPart, X ∈ D) ∧ cast (l.map realPart).prod = l.prod := by
  constructor
  · intro X hx
    obtain ⟨M,hm,rfl⟩ := List.mem_map.mp hx
    obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp (letters M hm)
    rwa [real_cast]
  rw [map_list_prod,List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro M hm
  obtain ⟨Y,_,rfl⟩ := Finset.mem_image.mp (letters M hm)
  exact congrArg cast (real_cast Y)

theorem signed_prod (ok : ∀ X ∈ D, RealSigned X) {l : List RealMat}
    (letters : ∀ X ∈ l, X ∈ D) : RealSigned l.prod := by
  induction l with
  | nil => exact .inl det_one
  | cons a l ih =>
    have g := ok a (letters a List.mem_cons_self)
    have p := ih (fun x hx => letters x (List.mem_cons_of_mem a hx))
    rw [List.prod_cons]
    exact (cast_signed _).mp (by
      rw [map_mul]
      exact ((cast_signed a).mpr g).mul ((cast_signed _).mpr p))

end CutOverlaps.PlaceSelect.Pencil
end

/-! Lift matrix words back to common words in the prescribed alphabet. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type*} [Group G] {S D E : Finset G} {x y z : G}

variable (π : G →* Mat)

theorem mat_inv (x : G) : π x⁻¹ = (π x)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← map_mul,inv_mul_cancel,map_one])).symm

theorem pos_image (hx : x ∈ pos D) : π x ∈ positive (D.image π) := by
  induction hx using Subsemigroup.closure_induction with
  | mem y hy => exact Subsemigroup.subset_closure (Finset.mem_image_of_mem _ hy)
  | mul _ _ _ _ u v => rw [map_mul]; exact mul_mem u v

theorem mon_image (hx : x ∈ mon D) : π x ∈ words (D.image π) := by
  induction hx using Submonoid.closure_induction with
  | mem y hy => exact Submonoid.subset_closure (Finset.mem_image_of_mem _ hy)
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ u v => rw [map_mul]; exact mul_mem u v

theorem lift_pos {M : Mat} (h : M ∈ positive (D.image π)) :
    ∃ x ∈ pos D, π x = M := by
  induction h using Subsemigroup.closure_induction with
  | mem Y hy =>
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x,Subsemigroup.subset_closure hx,rfl⟩
  | mul A B _ _ u v =>
    obtain ⟨x,hx,rfl⟩ := u
    obtain ⟨y,hy,rfl⟩ := v
    exact ⟨_,mul_mem hx hy,map_mul π _ _⟩

theorem lift_mon {M : Mat} (h : M ∈ words (D.image π)) :
    ∃ x ∈ mon D, π x = M := by
  rcases word_cases h with rfl|h
  · exact ⟨1,one_mem _,map_one _⟩
  obtain ⟨x,hx,rfl⟩ := lift_pos π h
  exact ⟨x,mon_of_pos hx,rfl⟩

theorem pos_range (D : Finset G) :
    (positive (D.image π) : Set Mat) = π '' (pos D : Set G) :=
  Set.ext fun _ => ⟨lift_pos π,by rintro ⟨_,h,rfl⟩; exact pos_image π h⟩

theorem packed_image (D : Finset G) (x y : G) :
    (packed D x y).image π =
      (insert 1 (D.image π)).image (fun M => π x*M*π y) := by
  simp only [packed,Finset.image_image,Finset.image_insert,map_one,Function.comp_def,map_mul]

theorem signed_image (ok : ∀ d ∈ D, Signed (π d)) :
    ∀ M ∈ D.image π, Signed M := by
  intro M hm
  obtain ⟨d,h,rfl⟩ := Finset.mem_image.mp hm
  exact ok d h

theorem signed_word (ok : ∀ d ∈ D, Signed (π d)) (hx : x ∈ mon D) : Signed (π x) :=
  Signed.word (signed_image π ok) (mon_image π hx)

end CutOverlaps.PlaceSelect.Pencil
end

/-! Products of all lengths are distinguished after passing to the real projective group. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil

variable {ι : Type} {U : Finset ι} {D : Finset RealMat}
    {W : ι → List RealMat} {h : List RealMat}

def assembled (W : ι → List RealMat) (h : List RealMat) {k : ℕ}
    (a : Fin k → ↥U) : RealMat :=
  (List.ofFn (fun j => (W (a j)).prod*h.prod)).prod

theorem cast_assembled {k : ℕ} (a : Fin k → ↥U) :
    cast (assembled W h a) = spells (fun i => cast (W i).prod) (cast h.prod) a := by
  simp [assembled,spells,map_list_prod,List.map_ofFn,Function.comp_def]

theorem signed_assembled (ok : ∀ X ∈ D, RealSigned X)
    (terms : ∀ i ∈ U, ∀ X ∈ W i, X ∈ D) (pad : ∀ X ∈ h, X ∈ D)
    {k : ℕ} (a : Fin k → ↥U) : RealSigned (assembled W h a) := by
  refine (cast_signed _).mp ?_
  rw [cast_assembled]
  have good : ∀ j : Fin k, Signed (cast (W (a j)).prod * cast h.prod) :=
    fun j => ((cast_signed _).mpr (signed_prod ok (terms _ (a j).property))).mul
      ((cast_signed _).mpr (signed_prod ok pad))
  have check : ∀ l : List Mat, (∀ Y ∈ l, Signed Y) → Signed l.prod := by
    intro l letters
    induction l with
    | nil => exact Signed.one
    | cons x l ih =>
      exact (letters x List.mem_cons_self).mul
        (ih (fun y hy => letters _ (List.mem_cons_of_mem _ hy)))
  apply check
  intro M hm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
  exact good j

theorem distinct_lists (ok : ∀ X ∈ D, RealSigned X)
    (terms : ∀ i ∈ U, ∀ X ∈ W i, X ∈ D) (pad : ∀ X ∈ h, X ∈ D)
    (free : Free (fun i => cast (W i).prod) U (cast h.prod)) :
    ∀ k : ℕ, ∀ a b : Fin k → ↥U,
      Equivalent (assembled W h a) (assembled W h b) → a = b := by
  intro k a b eq
  have h := normalized (signed_assembled ok terms pad a) (signed_assembled ok terms pad b) eq
  rw [cast_assembled,cast_assembled] at h
  exact free k a b h

end CutOverlaps.PlaceSelect.Pencil
end

/-! The group condition transfers simultaneous linear escape to the smaller semigroup, even when no proximal word was named in advance. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil
variable {G : Type*} [Group G] {S D E : Finset G} {x y z : G}

variable (π : G →* Mat)

theorem Carries.live (h : Carries S D) (full : Escapes (positive (S.image π))) :
    D.Nonempty := by
  by_contra empty
  rw [Finset.not_nonempty_iff_eq_empty] at empty
  obtain ⟨z,_,keep⟩ := h.conjugator
  obtain ⟨M,hm,avoid⟩ := full (fun _ => entry 0 1) (fun _ => entry_ne _ _)
  obtain ⟨x,hx,rfl⟩ := lift_pos π hm
  have e := keep x (grp_of_mon (mon_of_pos hx))
  rw [empty,grp,Finset.coe_empty,Subgroup.closure_empty,Subgroup.mem_bot] at e
  have one : x = 1 := by
    calc
      x = z⁻¹ * (z*x*z⁻¹) * z := by group
      _ = 1 := by rw [e]; simp
  apply avoid 0
  rw [one,map_one]
  exact Matrix.one_apply_ne (by decide)

theorem span_group (ok : ∀ d ∈ D, Signed (π d)) (live : D.Nonempty) (hx : x ∈ grp D) :
    fourth (π x) ∈ fourthSpan (positive (D.image π)) := by
  let s : Set Mat := positive (D.image π)
  have closed (d : G) (hd : d ∈ D) :
      (fourthSpan s).map (push (π d)) = fourthSpan s ∧
      (fourthSpan s).map (push (π d⁻¹)) = fourthSpan s := by
    rw [mat_inv]
    exact on_span (ok _ hd).ne (fun _ hy =>
      mul_mem (pos_image π (Subsemigroup.subset_closure hd)) hy)
  have use (a b : G) (ha : (fourthSpan s).map (push (π a)) = fourthSpan s)
      (hb : fourth (π b) ∈ fourthSpan s) : fourth (π (a*b)) ∈ fourthSpan s := by
    rw [← ha,map_mul]
    exact ⟨_,hb,push_fourth _ _⟩
  induction hx using Subgroup.closure_induction_left with
  | one =>
    obtain ⟨d,hd⟩ := live
    have mem : fourth (π d) ∈ fourthSpan s :=
      Submodule.subset_span ⟨_,pos_image π (Subsemigroup.subset_closure hd),rfl⟩
    simpa only [inv_mul_cancel] using use _ _ (closed d hd).2 mem
  | mul_left d hd y _ ih => exact use _ _ (closed d hd).1 ih
  | inv_mul_cancel d hd y _ ih => exact use _ _ (closed d hd).2 ih

theorem Carries.escapes (h : Carries S D) (ok : ∀ d ∈ S, Signed (π d))
    (full : Escapes (positive (S.image π))) : Escapes (positive (D.image π)) := by
  obtain ⟨z,hz,keep⟩ := h.conjugator
  have det := (signed_word π ok hz).ne
  have sign : ∀ d ∈ D, Signed (π d) :=
    fun _ hd => signed_word π ok (mon_of_pos (h.sub _ hd))
  intro f hf
  obtain ⟨M,hm,avoid⟩ := full (fun i => (f i).comp (sandwich (π z) (π z)⁻¹))
    (fun i => sandwich_ne det (adj_ne det) (hf i))
  obtain ⟨x,hx,rfl⟩ := lift_pos π hm
  have mem := span_group π sign (h.live π full) (keep _ (grp_of_mon (mon_of_pos hx)))
  rw [map_mul,map_mul,mat_inv] at mem
  exact transfer f mem avoid

end CutOverlaps.PlaceSelect.Pencil
end

/-! Theorem 4.13.1. Choose one spelling for each distinct projective element, using real lifts of determinant ±1. The finite list of connecting words is independent of the length and of the weights. -/

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Pencil

theorem real_selection (D : Finset RealMat)
    (ok : ∀ X ∈ D, RealSigned X)
    (dense : Dense (positive (D.image cast) : Set Mat)) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ H : Finset (List RealMat),
      (∀ l ∈ H, l ≠ [] ∧ ∀ Y ∈ l, Y ∈ D) ∧
      ∀ {ι : Type} (n : ℕ) (W : ι → List RealMat) (U : Finset ι) (w : ι → ℝ),
        (∀ i ∈ U, (W i).length ≤ n) →
        (∀ i ∈ U, ∀ X ∈ W i, X ∈ D) →
        (∀ i ∈ U, ∀ j ∈ U, Equivalent (W i).prod (W j).prod → i = j) →
        (∀ i ∈ U, 0 ≤ w i) →
        ∃ E ⊆ U, ∃ h ∈ H,
          c / ((n:ℝ)+1)^k * (∑ i ∈ U, w i) ≤ ∑ i ∈ E, w i ∧
          (∀ m : ℕ, ∀ a b : Fin m → ↥E,
            Equivalent (assembled W h a) (assembled W h b) → a = b) ∧
          (2 ≤ E.card → ∃ i j : ↥E, i ≠ j ∧
            Independent (cast ((W i).prod*h.prod)) (cast ((W j).prod*h.prod))) := by
  have complex : ∀ M ∈ D.image cast, Signed M := by
    intro M hm
    obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hm
    exact (cast_signed X).mpr (ok X hx)
  obtain ⟨k,c,pos,H,hH,choose⟩ := select complex dense
  refine ⟨k,c,pos,H.image (List.map realPart),?_,?_⟩
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨by simpa using (hH p hp).1,(decode (hH p hp).2).1⟩
  intro ι n W U w len terms disjoint nonneg
  let X := fun i => cast (W i).prod
  have short : ∀ i ∈ U, Short (D.image cast) n (X i) := by
    intro i hi
    refine ⟨(W i).map cast,?_,by simpa using len i hi,(map_list_prod cast (W i)).symm⟩
    intro M hm
    obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hm
    exact Finset.mem_image_of_mem _ (terms i hi _ hy)
  have injective : Set.InjOn X ↑U := by
    intro i hi j hj eq
    apply disjoint i hi j hj
    refine ⟨1,one_ne_zero,?_⟩
    rw [one_smul,← real_cast (W i).prod,← real_cast (W j).prod]
    exact congrArg realPart eq
  obtain ⟨E,sub,p,hp,cost,free,sep⟩ := choose n X U w short injective nonneg
  obtain ⟨pad,eff⟩ := decode (hH p hp).2
  rw [← eff] at free sep
  refine ⟨E,sub,p.map realPart,Finset.mem_image_of_mem _ hp,?_,
    distinct_lists ok (fun i hi => terms i (sub hi)) pad free,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
    exact cost
  intro many
  obtain ⟨i,j,ind⟩ := sep many
  refine ⟨i,j,?_,?_⟩
  · rintro rfl
    exact different ind rfl
  rw [map_mul,map_mul]
  exact ind

end CutOverlaps.PlaceSelect.Pencil
end
