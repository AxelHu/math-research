import CutOverlaps.ConformalFlags
import CutOverlaps.PlaceSelectBasic
import CutOverlaps.PlaceSelectFieldSpectral
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.TautoSet

/-! Read finitely many coefficients at an arbitrary non-Archimedean
place in the complex matrix implementation. No completeness, density
or cardinality requirement is placed on the original valued field. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}

open Cardinal

def Readable (v : AbsoluteValue K ℝ) : Prop :=
  ∀ R : Subfield K, Countable R → ∃ (u : R →+* ℂ) (w : Place), ∀ x, w (u x) = v x

theorem complex (v : Place) : Readable v :=
  fun R _ => ⟨R.subtype,v,fun _ => rfl⟩

theorem countable_embedding (F : Type) [Field F] [CharZero F] [Countable F] :
    Nonempty (F →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have card := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 (aleph0_lt_continuum.trans_eq mk_complex.symm)
  have le : #s ≤ #t := mk_le_aleph0.trans
    ((aleph0_lt_continuum.le.trans_eq mk_complex.symm).trans_eq card)
  obtain ⟨e⟩ := (le_def _ _).mp le
  let X := Algebra.adjoin ℚ (Set.range (Subtype.val : s → F))
  let f := (ht.1.comp e e.injective).aevalEquiv
  let Y := Algebra.adjoin ℚ (Set.range ((Subtype.val : t → ℂ) ∘ e))
  let g : X →ₐ[ℚ] ℂ := Y.val.comp (f.toAlgHom.comp hs.1.aevalEquiv.symm.toAlgHom)
  have inj : Function.Injective g :=
    Subtype.val_injective.comp (f.injective.comp hs.1.aevalEquiv.symm.injective)
  letI := g.toRingHom.toAlgebra
  letI : Algebra.IsAlgebraic X F := hs.isAlgebraic
  letI : Module.IsTorsionFree X ℂ :=
    (Module.isTorsionFree_iff_algebraMap_injective (R:=X) (A:=ℂ)).mpr inj
  let h : F →ₐ[X] ℂ := IsAlgClosed.lift
  exact ⟨h.toRingHom⟩

open UniformSpace

theorem nonarchimedean [CharZero K] {v : AbsoluteValue K ℝ}
    (h : IsNonarchimedean v) : Readable v := by
  intro R count
  obtain ⟨u⟩ := countable_embedding R
  let a := v.comp R.subtype.injective
  by_cases nt : a.IsNontrivial
  · letI := a.toNormedField
    letI : NontriviallyNormedField R := ⟨nt.exists_abv_gt_one⟩
    letI : IsUltrametricDist R :=
      IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
        (fun x y => h x.val y.val)
    letI : NontriviallyNormedField (Completion R) := by
      refine NontriviallyNormedField.mk ?_
      obtain ⟨x,hx⟩ := nt.exists_abv_gt_one
      refine ⟨(x : Completion R),?_⟩
      rw [Completion.norm_coe]
      exact hx
    letI : IsUltrametricDist (Completion R) := by
      apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      intro x y
      induction x, y using Completion.induction_on₂ with
      | hp => apply isClosed_le <;> fun_prop
      | ih x y =>
        rw [←Completion.coe_add,Completion.norm_coe,Completion.norm_coe,Completion.norm_coe]
        exact h x.val y.val
    let j := Completion.coeRingHom (α := ↥R)
    obtain ⟨w,_,hw⟩ := FieldTools.transport (K := Completion R) u j u.injective j.injective
    exact ⟨u,w,fun x => (hw x).trans (Completion.norm_coe x)⟩
  refine ⟨u,AbsoluteValue.trivial,fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  rw [AbsoluteValue.trivial_apply ((map_ne_zero_iff u u.injective).mpr z)]
  exact (AbsoluteValue.not_isNontrivial_apply nt z).symm

end CutOverlaps.PlaceSelect.Slopes
end

/-! Heights in fixed bases for arbitrary real-valued places.
The Plücker coordinates of a frame are exactly its maximal minors. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}

abbrev Frame (K : Type) (ι : Type*) (k : ℕ) := Matrix ι (Fin k) K
abbrev Mat (K : Type) (ι : Type*) := Matrix ι ι K
abbrev Row (ι : Type*) (k : ℕ) := Fin k → ι

def plucker (U : Frame K ι k) (I : Row ι k) : K := (U.submatrix I id).det

variable [Fintype ι] [Nonempty ι]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {B C : Mat K ι} {U : Frame K ι k}

def volume (v : AbsoluteValue K ℝ) (U : Frame K ι k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun I => v (plucker U I))

def width (v : AbsoluteValue K ℝ) (B : Mat K ι) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun z : Row ι k × Row ι k => v (B.submatrix z.1 z.2).det)

def peak (v : AbsoluteValue K ℝ) (B : Mat K ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun z : ι × ι => v (B z.1 z.2))

theorem volume_le {r : ℝ} : volume v U ≤ r ↔ ∀ I, v (plucker U I) ≤ r := by
  simp [volume,Finset.sup'_le_iff]

theorem minor_le (v : AbsoluteValue K ℝ) (B : Mat K ι) (I J : Row ι k) :
    v (B.submatrix I J).det ≤ width v B k :=
  Finset.le_sup' (s := Finset.univ) (f := fun z : Row ι k × Row ι k =>
    v (B.submatrix z.1 z.2).det) (Finset.mem_univ (I,J))

theorem width_nonneg (v : AbsoluteValue K ℝ) (B : Mat K ι) (k : ℕ) : 0 ≤ width v B k :=
  (v.nonneg _).trans (minor_le v B (Classical.arbitrary (Row ι k)) (Classical.arbitrary _))

theorem width_le {r : ℝ} :
    width v B k ≤ r ↔ ∀ I J : Row ι k, v (B.submatrix I J).det ≤ r := by
  simp [width,Finset.sup'_le_iff]

theorem volume_mul (v : AbsoluteValue K ℝ) (U : Frame K ι k)
    (T : Mat K (Fin k)) : volume v (U*T) = volume v U * v T.det := by
  have e (I : Row ι k) : plucker (U*T) I = plucker U I * T.det := by
    rw [plucker,Matrix.submatrix_mul U T I id id Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.det_mul,plucker]
  apply le_antisymm
  · apply volume_le.mpr
    intro I
    rw [e,map_mul]
    exact mul_le_mul_of_nonneg_right (volume_le.mp le_rfl I) (v.nonneg _)
  obtain ⟨I,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun I => v (plucker U I))
  change volume v U = _ at eq
  rw [eq,←map_mul,←e]
  exact volume_le.mp le_rfl I

variable (u : K →+* L) (h : ∀ x, w (u x) = v x)
include h

theorem volume_map (U : Frame K ι k) : volume w (U.map u) = volume v U := by
  have e (I : Row ι k) : plucker (U.map u) I = u (plucker U I) :=
    (u.map_det (U.submatrix I id)).symm
  simp only [volume,e,h]

theorem width_map (B : Mat K ι) (k : ℕ) : width w (B.map u) k = width v B k := by
  have e (I J : Row ι k) : ((B.map u).submatrix I J).det = u (B.submatrix I J).det :=
    (u.map_det (B.submatrix I J)).symm
  simp only [width,e,h]

theorem peak_map (B : Mat K ι) : peak w (B.map u) = peak v B := by
  simp only [peak,Matrix.map_apply,h]

end CutOverlaps.PlaceSelect.Slopes
end

/-! The Plücker expansion hypotheses on two frames and equality of
their output planes give a common matrix of output vectors. The input
frames need not be compatible at different cuts. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}
variable [Fintype ι] [Nonempty ι]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {B C : Mat K ι} {U V : Frame K ι k}
    {H J : ℝ}

def Expanding (v : AbsoluteValue K ℝ) (B : Mat K ι) (U : Frame K ι k) (J : ℝ) : Prop :=
  width v B k * volume v U ≤ J * volume v (B*U)

def Planes (v : AbsoluteValue K ℝ) (B C : Mat K ι) (k : ℕ) (J : ℝ) : Prop :=
  ∃ U V : Frame K ι k, 0 < volume v U ∧ 0 < volume v V ∧
    (B*U).mulVecLin.range = (C*V).mulVecLin.range ∧
    Expanding v B U J ∧ Expanding v C V J

def Shared (v : AbsoluteValue K ℝ) (B C : Mat K ι) (U V : Frame K ι k) (J : ℝ) : Prop :=
  B*U = C*V ∧ 0 < volume v (B*U) ∧ Expanding v B U J ∧ Expanding v C V J

omit [Fintype ι] [Nonempty ι] in
theorem change_frame (h : U.mulVecLin.range ≤ V.mulVecLin.range) :
    ∃ T : Mat K (Fin k), U = V*T := by
  have hcol (j : Fin k) : ∃ x, V *ᵥ x = U.col j :=
    h (show U.col j ∈ U.mulVecLin.range from ⟨Pi.single j 1,Matrix.mulVec_single_one U j⟩)
  choose t ht using hcol
  refine ⟨Matrix.of fun i j => t j i,?_⟩
  ext i j
  exact (congrFun (ht j) i).symm

theorem Planes.shared (q : Planes v B C k J) (p : 0 < width v B k) (pos : 0 < J) :
    ∃ U V : Frame K ι k, Shared v B C U V J := by
  obtain ⟨U,V,pu,_,same,eu,ev⟩ := q
  obtain ⟨T,e⟩ := change_frame same.le
  refine ⟨U,V*T,by rw [e,Matrix.mul_assoc],?_,eu,?_⟩
  · exact pos_of_mul_pos_right ((mul_pos p pu).trans_le eu) pos.le
  · unfold Expanding
    rw [←Matrix.mul_assoc,volume_mul,volume_mul,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ev (v.nonneg _)

theorem Shared.map (u : K →+* L) (h : ∀ x, w (u x) = v x) :
    Shared w (B.map u) (C.map u) (U.map u) (V.map u) J ↔ Shared v B C U V J := by
  have inj : Function.Injective (fun M : Frame K ι k => M.map u) := by
    intro X Y e
    ext i j
    exact u.injective (congrArg (fun M : Frame L ι k => M i j) e)
  simp only [Shared,Expanding,←Matrix.map_mul,volume_map u h,width_map u h]
  exact and_congr_left' inj.eq_iff

end CutOverlaps.PlaceSelect.Slopes
end

/-! Multiplication on either side by a fixed invertible matrix changes
each maximal minor norm by bounded factors. The constants here are
independent of the length of a word. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}
variable [Fintype ι] [Nonempty ι]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {B C : Mat K ι} {U V : Frame K ι k}
    {H J : ℝ}

omit [Nonempty ι] in
theorem expansion (X Y : Mat K ι) (I J : Row ι k) :
    ((X*Y).submatrix I J).det =
      ∑ T : Row ι k, (X.submatrix I T).det * ∏ j, Y (T j) (J j) := by
  simp only [Matrix.det_apply',Matrix.submatrix_apply,Matrix.mul_apply,Fintype.prod_sum,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib,mul_assoc]

theorem right (v : AbsoluteValue K ℝ) (Y : Mat K ι) (k : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ X : Mat K ι, width v (X*Y) k ≤ L * width v X k := by
  let f (J : Row ι k) := ∑ T : Row ι k, v (∏ j, Y (T j) (J j))
  obtain ⟨J,_,hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨max 1 (f J),le_max_left _ _,fun X => width_le.mpr ?_⟩
  intro I W
  rw [expansion]
  apply (v.sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((hj W (Finset.mem_univ _)).trans (le_max_right 1 _)) (width_nonneg v X k))
  dsimp only [f]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro T _
  rw [map_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (minor_le v X I T) (v.nonneg _)

theorem width_pos (v : AbsoluteValue K ℝ) (inv : B*C = 1) (l : k ≤ Fintype.card ι) :
    0 < width v B k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card ι by rwa [Fintype.card_fin])
  obtain ⟨L,hl,cap⟩ := right v C k
  have pos := (minor_le v (B*C) e e).trans (cap B)
  rw [inv,Matrix.submatrix_one_embedding,Matrix.det_one,map_one] at pos
  exact pos_of_mul_pos_right (zero_lt_one.trans_le pos) (zero_le_one.trans hl)

theorem width_transpose (v : AbsoluteValue K ℝ) (X : Mat K ι) (k : ℕ) :
    width v Xᵀ k = width v X k := by
  have le (X : Mat K ι) : width v Xᵀ k ≤ width v X k := by
    apply width_le.mpr
    intro I J
    rw [←Matrix.det_transpose]
    exact minor_le v X J I
  exact le_antisymm (le X) (by simpa only [Matrix.transpose_transpose] using le Xᵀ)

theorem sandwich (v : AbsoluteValue K ℝ) (Y Z : Mat K ι) (k : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ X : Mat K ι, width v (Y*X*Z) k ≤ L * width v X k := by
  obtain ⟨L,l,hl⟩ := right v Yᵀ k
  obtain ⟨R,r,hr⟩ := right v Z k
  refine ⟨R*L,one_le_mul_of_one_le_of_one_le r l,fun X => (hr _).trans ?_⟩
  have left := hl Xᵀ
  rw [←Matrix.transpose_mul,width_transpose,width_transpose] at left
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left left (zero_le_one.trans r)

end CutOverlaps.PlaceSelect.Slopes
end

/-! A single quotient test involves finitely many entries, even when
the original place is on a field too large to embed into the complex numbers. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}

variable [Fintype ι]

structure Data (K : Type) (ι : Type*) [Fintype ι] where
  B : Mat K ι
  C : Mat K ι
  E : Mat K ι
  D : Mat K ι
  U : ∀ i : Fin (Fintype.card ι), Frame K ι (i.val+1)
  V : ∀ i : Fin (Fintype.card ι), Frame K ι (i.val+1)

namespace Data

def map (t : Data K ι) (u : K →+* L) : Data L ι :=
  ⟨t.B.map u,t.C.map u,t.E.map u,t.D.map u,fun i => (t.U i).map u,fun i => (t.V i).map u⟩

open Cardinal

theorem reduce (t : Data K ι) :
    ∃ (R : Subfield K) (_ : Countable R) (q : Data R ι), q.map R.subtype = t := by
  let a (B : Mat K ι) := Set.range fun ij : ι × ι => B ij.1 ij.2
  let b (U : ∀ i : Fin (Fintype.card ι), Frame K ι (i.val+1)) :=
    Set.range fun s : (Σ i : Fin (Fintype.card ι), ι × Fin (i.val+1)) => U s.1 s.2.1 s.2.2
  let S := a t.B ∪ a t.C ∪ a t.E ∪ a t.D ∪ b t.U ∪ b t.V
  have finite : S.Finite := by
    dsimp only [S,a,b]
    exact (((((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union
        (Set.finite_range _)).union (Set.finite_range _)
  let R := Subfield.closure S
  letI : Finite S := finite
  have count : Countable R := mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans (max_le mk_le_aleph0 le_rfl))
  let cell (x : K) : R := if h : x ∈ S then ⟨x,Subfield.subset_closure h⟩ else 0
  let q : Data R ι := ⟨t.B.map cell,t.C.map cell,t.E.map cell,t.D.map cell,
    fun i => (t.U i).map cell,fun i => (t.V i).map cell⟩
  have sq {B : Mat K ι} (h : a B ⊆ S) : (B.map cell).map R.subtype = B := by
    ext i j
    exact congrArg R.subtype (dif_pos (h (Set.mem_range_self (f :=
      fun ij : ι × ι => B ij.1 ij.2) (i,j))) : cell (B i j) = _)
  have rect {U : ∀ i : Fin (Fintype.card ι), Frame K ι (i.val+1)}
      (h : b U ⊆ S) :
      (fun i => ((U i).map cell).map R.subtype) = U := by
    funext i
    ext x y
    have hx : U i x y ∈ S := h ⟨⟨i,x,y⟩,rfl⟩
    exact congrArg R.subtype (dif_pos hx : cell (U i x y) = _)
  refine ⟨R,count,q,?_⟩
  unfold Data.map q
  rw [sq (B := t.B) (by unfold S; tauto_set),
    sq (B := t.C) (by unfold S; tauto_set),sq (B := t.E) (by unfold S; tauto_set),
    sq (B := t.D) (by unfold S; tauto_set),rect (U := t.U) (by unfold S; tauto_set),
    rect (U := t.V) (by unfold S; tauto_set)]

end Data

end CutOverlaps.PlaceSelect.Slopes
end

/-! Only this step uses the ordered tuple convention for the exterior
matrices. The inverse factorial compensates for the repeated orderings. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}

variable [Fintype ι] [Nonempty ι] {v : Place} {B C : Mat ℂ ι}
    {U V : Frame ℂ ι k} {J R : ℝ}

omit [Nonempty ι] in
theorem action (B : Mat ℂ ι) (U : Frame ℂ ι k) (hk : k ≤ Fintype.card ι) :
    Flags.wedge B k *ᵥ plucker U = plucker (B*U) := by
  let e : Fin k ↪ ι := (Fin.castLEEmb hk).trans (Fintype.equivFin ι).symm.toEmbedding
  let A : Mat ℂ ι := Matrix.of fun i => Function.extend e (U i) 0
  have cut : A.submatrix id e = U := by
    ext i j
    exact e.injective.extend_apply (U i) 0 j
  have act : (B*A).submatrix id e = B*U := by
    rw [Matrix.submatrix_mul B A id id e Function.bijective_id,Matrix.submatrix_id_id,cut]
  have col (X : Mat ℂ ι) : plucker (X.submatrix id e) = (Flags.table X k).col e := rfl
  have eq : Flags.wedge B k * Flags.table A k = Flags.table (B*A) k := by
    have ne : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [Flags.wedge,Matrix.smul_mul,Flags.table_mul,inv_smul_smul₀ ne]
  rw [←act,←cut,col,col,←Matrix.mulVec_single_one,Matrix.mulVec_mulVec,eq,
    Matrix.mulVec_single_one]

theorem expand (q : Expanding v B U J) (hk : k ≤ Fintype.card ι)
    (scale : (v (k.factorial:ℂ))⁻¹ ≤ R) :
    Flags.Expands v (Flags.wedge B k) (R*J) (plucker (B*U)) := by
  refine ⟨_,action B U hk,?_⟩
  rw [Flags.wedge_size]
  change volume v U * ((v (k.factorial:ℂ))⁻¹ * width v B k) ≤ R*J*volume v (B*U)
  have nonneg : 0 ≤ R := (inv_nonneg.mpr (v.nonneg _)).trans scale
  rw [mul_left_comm,mul_comm (volume v U),mul_assoc R]
  exact mul_le_mul scale q (mul_nonneg (width_nonneg _ _ _) (Flags.height_nn v (plucker U))) nonneg

theorem align (q : Shared v B C U V J) (hk : k ≤ Fintype.card ι)
    (scale : (v (k.factorial:ℂ))⁻¹ ≤ R) :
    Flags.Aligned v B C k (R*J) := by
  have pos : 0 < Flags.height v (plucker (B*U)) := q.2.1
  refine ⟨_,Flags.height_pos.mp pos,expand q.2.2.1 hk scale,?_⟩
  rw [q.1]
  exact expand q.2.2.2 hk scale

end CutOverlaps.PlaceSelect.Slopes
end

/-! The top exterior direction is automatically common. This is also
valid when no proper gap is unbounded, so there are no input flags. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}
variable [Fintype ι] [Nonempty ι]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {B C : Mat K ι} {U V : Frame K ι k}
    {H J : ℝ}

omit [Fintype ι] [Nonempty ι] in
theorem compare_rows (v : AbsoluteValue K ℝ) (X : Mat K ι) (e : Fin k ≃ ι)
    (I J : Row ι k) :
    v (X.submatrix I J).det ≤ v (X.submatrix e J).det := by
  by_cases inj : Function.Injective I
  · let u := e.symm ∘ I
    let σ := Equiv.ofBijective u
      (Finite.injective_iff_bijective.mp (e.symm.injective.comp inj))
    have eq : (X.submatrix e J).submatrix σ id = X.submatrix I J := by
      ext a b
      change X (e (e.symm (I a))) (J b) = _
      rw [e.apply_symm_apply]
      rfl
    rw [←eq,Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,v.map_neg]
  obtain ⟨a,b,eq,ne⟩ := Function.not_injective_iff.mp inj
  rw [Matrix.det_zero_of_row_eq ne ?_,map_zero]
  · exact v.nonneg _
  exact funext fun j => by simp [eq]

theorem width_top (v : AbsoluteValue K ℝ) (X : Mat K ι) (e : Fin k ≃ ι) :
    width v X k = v X.det := by
  rw [←Matrix.det_submatrix_equiv_self e X]
  refine le_antisymm (width_le.mpr fun I J => (compare_rows v X e I J).trans ?_)
    (minor_le v X e e)
  rw [←Matrix.det_transpose,←Matrix.det_transpose (X.submatrix e e)]
  exact compare_rows v Xᵀ e J e

theorem columns (v : AbsoluteValue K ℝ) (X : Mat K ι) (e : Fin k ≃ ι) :
    volume v (X.submatrix id e) = v X.det := by
  refine le_antisymm ((volume_le.mpr fun I => minor_le v X I e).trans_eq (width_top v X e)) ?_
  rw [←Matrix.det_submatrix_equiv_self e X]
  exact (volume_le (v := v) (U := X.submatrix id e)).mp le_rfl e

variable {D E : Mat K ι}

theorem last (v : AbsoluteValue K ℝ) (a : B*E = 1) (b : D*C = 1) (p : 1 ≤ J)
    (eq : k = Fintype.card ι) :
    ∃ U V : Frame K ι k, Shared v B C U V J := by
  let e := (Fintype.equivFinOfCardEq eq.symm).symm
  have hit {X Y : Mat K ι} (h : X*Y = 1) :
      X * Y.submatrix id e = (1 : Mat K ι).submatrix id e := by
    rw [←h,Matrix.submatrix_mul X Y id id e Function.bijective_id,
      Matrix.submatrix_id_id]
  have exp {X Y : Mat K ι} (h : X*Y = 1) : Expanding v X (Y.submatrix id e) J := by
    rw [Expanding,hit h,width_top v X e,columns,columns,←map_mul,←Matrix.det_mul,h,
      Matrix.det_one,map_one,mul_one]
    exact p
  have c := mul_eq_one_comm.mp b
  refine ⟨E.submatrix id e,D.submatrix id e,(hit a).trans (hit c).symm,?_,exp a,exp c⟩
  rw [hit a,columns,Matrix.det_one,map_one]
  exact one_pos

end CutOverlaps.PlaceSelect.Slopes
end

/-! Pull the fixed comparison estimate back to the place of the
original matrices, with unchanged constants. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}
variable [Fintype ι] [Nonempty ι]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {B C : Mat K ι} {U V : Frame K ι k}
    {H J : ℝ}

variable {R : ℝ}

def Gap (v : AbsoluteValue K ℝ) (B : Mat K ι) (k : ℕ) (J : ℝ) :=
  J * width v B k * width v B (k+2) < width v B (k+1)^2

def Same (v : AbsoluteValue K ℝ) (B C : Mat K ι) (H : ℝ) :=
  ∀ k ≤ Fintype.card ι, width v B k ≤ H * width v C k

namespace Data

def Valid (v : AbsoluteValue K ℝ) (t : Data K ι) (H J R : ℝ) :=
  t.B*t.E = 1 ∧ t.D*t.C = 1 ∧ Same v t.C t.B H ∧ Same v t.B t.C H ∧
  ∀ i : Fin (Fintype.card ι), (v ((i.val+1).factorial:K))⁻¹ ≤ R ∧
    (Gap v t.B i.val (R*J) → Shared v t.B t.C (t.U i) (t.V i) J)

theorem valid_map (u : K →+* L) (h : ∀ x, w (u x) = v x) (t : Data K ι) :
    Valid w (t.map u) H J R ↔ Valid v t H J R := by
  have inv (X Y : Mat K ι) : X.map u * Y.map u = 1 ↔ X*Y = 1 := by
    have inj : Function.Injective (fun M : Mat K ι => M.map u) := by
      intro A B eq
      ext i j
      exact u.injective (congrArg (fun M : Mat L ι => M i j) eq)
    rw [←Matrix.map_mul,←show (1 : Mat K ι).map u = 1 from map_one u.mapMatrix]
    exact inj.eq_iff
  have nat (n : ℕ) : w (n:L) = v (n:K) := by simpa only [map_natCast] using h (n:K)
  simp only [Valid,map,inv,Same,Gap,width_map u h,nat,Shared.map u h]

theorem at_complex {a : Place} {t : Data ℂ ι} (h : Valid a t H J R)
    (pH : 1 ≤ H) (pR : 0 ≤ R) (pJ : 0 ≤ J) :
    peak a (t.D*t.B) ≤ Flags.cost (Fintype.card ι) (H^2*(R*J)) (Fintype.card ι) := by
  obtain ⟨b,c,x,y,z⟩ := h
  have tests : Flags.Tests a t.B t.C (R*J) := by
    intro k l gap
    have test := z ⟨k,l⟩
    exact align (test.2 gap) l test.1
  exact Flags.quotient_bound (v := a) (B := t.B) (C := t.C)
    (H := H) x y b c tests pH (mul_nonneg pR pJ)

theorem estimate (h : Readable v) (t : Data K ι) (ok : Valid v t H J R)
    (pH : 1 ≤ H) (pR : 0 ≤ R) (pJ : 0 ≤ J) :
    peak v (t.D*t.B) ≤ Flags.cost (Fintype.card ι) (H^2*(R*J)) (Fintype.card ι) := by
  obtain ⟨F,count,s,rfl⟩ := t.reduce
  obtain ⟨u,a,val⟩ := h F count
  let z := v.comp F.subtype.injective
  have e : ∀ x, a (u x) = z x := val
  have i : ∀ x, v (F.subtype x) = z x := fun _ => rfl
  have test := (valid_map u e s).mpr ((valid_map F.subtype i s).mp ok)
  have bound := at_complex test pH pR pJ
  simp only [map,←Matrix.map_mul,peak_map u e] at bound
  simpa only [map,←Matrix.map_mul,peak_map F.subtype i] using bound

end Data

end CutOverlaps.PlaceSelect.Slopes
end

/-! The designated cuts are precisely the proper degrees with
unbounded gap in the original family. Bounded left and right factors
do not introduce any further large gaps. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}
variable [Fintype ι] [Nonempty ι]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {B C : Mat K ι} {U V : Frame K ι k}
    {H J : ℝ}

open Filter

omit [Nonempty ι] in
def orthogonal (X : Mat K ι) : Prop := Xᵀ * X = 1

def padded (Γ F : Set (Mat K ι)) :=
  {X | ∃ Y ∈ F, ∃ Z ∈ F, ∃ B ∈ Γ, X = Y*B*Z}

def cuts (v : AbsoluteValue K ℝ) (Γ : Set (Mat K ι)) :=
  {j : ℕ | 0 < j ∧ j < Fintype.card ι ∧ ∀ r : ℝ, ∃ B ∈ Γ, Gap v B (j-1) r}

omit [Nonempty ι] in
theorem orthogonal.mul (b : orthogonal B) (c : orthogonal C) : orthogonal (B*C) := by
  change Bᵀ * B = 1 at b
  rw [orthogonal,Matrix.transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc Cᵀ Bᵀ,
    b,Matrix.mul_one]
  exact c

theorem Gap.lower (h : Gap v B k H) (le : J ≤ H) : Gap v B k J :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (width_nonneg v B k)) (width_nonneg v B (k+2))) h

theorem bounded_pair (v : AbsoluteValue K ℝ) {Γ : Set (Mat K ι)}
    {Y Z : Mat K ι} (y : orthogonal Y) (z : orthogonal Z)
    (b : ∀ X ∈ Γ, ¬Gap v X k H) :
    ∀ᶠ r : ℝ in atTop, ∀ X ∈ Γ, ¬Gap v (Y*X*Z) k r := by
  obtain ⟨L,l,hl⟩ := sandwich v Yᵀ Zᵀ k
  obtain ⟨Q,_,hq⟩ := sandwich v Y Z (k+1)
  obtain ⟨R,_,hr⟩ := sandwich v Yᵀ Zᵀ (k+2)
  have cancel (X : Mat K ι) : Yᵀ * (Y*X*Z) * Zᵀ = X := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,show Yᵀ*Y=1 from y,Matrix.one_mul,
      Matrix.mul_assoc,show Z*Zᵀ=1 from mul_eq_one_comm.mp z,Matrix.mul_one]
  let M := max H 0
  have pM : 0 ≤ M := le_max_right _ _
  filter_upwards [eventually_ge_atTop (Q^2*M*L*R)] with a ha X hx
  let T := Y*X*Z
  have lo : width v X k ≤ L * width v T k := by simpa only [T,cancel] using hl T
  have hi : width v X (k+2) ≤ R * width v T (k+2) := by simpa only [T,cancel] using hr T
  have old : width v X (k+1)^2 ≤ M * width v X k * width v X (k+2) :=
    le_of_not_gt (fun h => b X hx (Gap.lower h (le_max_left _ _)))
  change ¬ a * width v T k * width v T (k+2) < width v T (k+1)^2
  have aa := width_nonneg v T k
  have bb := width_nonneg v T (k+2)
  apply not_lt.mpr
  calc
    _ ≤ (Q * width v X (k+1))^2 :=
      pow_le_pow_left₀ (width_nonneg _ _ _) (hq X) 2
    _ = Q^2 * width v X (k+1)^2 := mul_pow _ _ _
    _ ≤ Q^2 * (M * (L * width v T k) * (R * width v T (k+2))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact old.trans (mul_le_mul (mul_le_mul_of_nonneg_left lo pM) hi
        (width_nonneg _ _ _) (mul_nonneg pM (mul_nonneg (zero_le_one.trans l) aa)))
    _ = Q^2*M*L*R * width v T k * width v T (k+2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha aa) bb

theorem no_new_cuts (v : AbsoluteValue K ℝ) (Γ : Set (Mat K ι)) {F : Set (Mat K ι)}
    (finite : F.Finite) (stable : ∀ Y ∈ F, orthogonal Y) :
    ∀ᶠ r : ℝ in atTop, ∀ i : Fin (Fintype.card ι), i.val+1 < Fintype.card ι →
      ∀ X ∈ padded Γ F, Gap v X i.val r → i.val+1 ∈ cuts v Γ := by
  apply eventually_all.mpr
  intro i
  by_cases last : i.val+1 < Fintype.card ι
  · by_cases live : i.val+1 ∈ cuts v Γ
    · exact Eventually.of_forall fun _ _ _ _ _ => live
    have neg : ¬ ∀ r : ℝ, ∃ X ∈ Γ, Gap v X i.val r := by
      intro a
      exact live ⟨Nat.succ_pos _,last,a⟩
    push Not at neg
    obtain ⟨H,b⟩ := neg
    have all : ∀ᶠ r : ℝ in atTop, ∀ Y ∈ F, ∀ Z ∈ F, ∀ X ∈ Γ, ¬Gap v (Y*X*Z) i.val r :=
      (eventually_all_finite finite).mpr fun Y y =>
        (eventually_all_finite finite).mpr fun Z z => bounded_pair v (stable Y y) (stable Z z) b
    filter_upwards [all] with a ha _
    rintro _ ⟨Y,y,Z,z,X,hx,rfl⟩ g
    exact (ha Y y Z z X hx g).elim
  exact Eventually.of_forall fun _ lt => (last lt).elim

end CutOverlaps.PlaceSelect.Slopes
end

/-! The partial flag quotient estimate in the original degrees. The
constant is uniform over the full family and both finite multiplier
sets. The hypotheses are made on actual input frames, with equality
of the corresponding output subspaces. -/

noncomputable section
open Set Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Slopes

variable {ι : Type*} {K L : Type} [Field K] [Field L] {k : ℕ}
variable [Fintype ι] [Nonempty ι]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {B C : Mat K ι} {U V : Frame K ι k}
    {H J : ℝ}

open Filter

theorem volume_nonneg (v : AbsoluteValue K ℝ) (U : Frame K ι k) : 0 ≤ volume v U :=
  (v.nonneg _).trans (volume_le.mp le_rfl (Classical.arbitrary _))

theorem Planes.weaken (q : Planes v B C k J) (le : J ≤ H) : Planes v B C k H := by
  obtain ⟨U,V,u,a,s,f,g⟩ := q
  exact ⟨U,V,u,a,s,f.trans (mul_le_mul_of_nonneg_right le (volume_nonneg v (B*U))),
    g.trans (mul_le_mul_of_nonneg_right le (volume_nonneg v (C*V)))⟩

theorem bound (h : Readable v) {Γ F : Set (Mat K ι)} (s : ∀ X ∈ Γ, orthogonal X)
    (fin : F.Finite) (r : ∀ X ∈ F, orthogonal X) (pH : 1 ≤ H) (J : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ X ∈ padded Γ F, ∀ Y ∈ padded Γ F,
      Same v X Y H → Same v Y X H → (∀ k ∈ cuts v Γ, Planes v X Y k J) →
      peak v (Y⁻¹*X) ≤ M := by
  have stable : ∀ X ∈ padded Γ F, orthogonal X := by
    rintro _ ⟨P,hP,Q,hQ,Z,hZ,rfl⟩
    exact ((r P hP).mul (s Z hZ)).mul (r Q hQ)
  have scale : ∀ᶠ R : ℝ in atTop, ∀ i : Fin (Fintype.card ι),
      (v ((i.val+1).factorial:K))⁻¹ ≤ R :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨R,pR,sc⟩ := ((eventually_ge_atTop (1:ℝ)).and scale).exists
  obtain ⟨A,pA,pa,cut⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop J).and (no_new_cuts v Γ fin r))).exists
  have positive : 0 < A := zero_lt_one.trans_le pA
  have nn : 0 ≤ R := zero_le_one.trans pR
  refine ⟨Flags.cost (Fintype.card ι) (H^2*(R*A)) (Fintype.card ι),
    Flags.cost_positive _ _ (mul_nonneg (sq_nonneg _) (mul_nonneg nn positive.le)),?_⟩
  intro X hx Y hy left right planes
  have x : X*Xᵀ = 1 := mul_eq_one_comm.mp (stable X hx)
  have y : Yᵀ*Y = 1 := stable Y hy
  have aux (i : Fin (Fintype.card ι)) :
      ∃ U V : Frame K ι (i.val+1), Gap v X i.val (R*A) → Shared v X Y U V A := by
    by_cases gap : Gap v X i.val (R*A)
    · suffices ∃ U V : Frame K ι (i.val+1), Shared v X Y U V A by
        obtain ⟨U,V,e⟩ := this
        exact ⟨U,V,fun _ => e⟩
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with lt|eq
      · have yes := cut i lt X hx (gap.lower (le_mul_of_one_le_left positive.le pR))
        exact ((planes _ yes).weaken pa).shared (width_pos v x lt.le) positive
      exact last v x y pA eq
    exact ⟨0,0,fun g => (gap g).elim⟩
  choose U V ok using aux
  let t : Data K ι := ⟨X,Y,Xᵀ,Yᵀ,U,V⟩
  have valid : Data.Valid v t H A R :=
    ⟨x,y,right,left,fun i => ⟨sc i,ok i⟩⟩
  rw [Matrix.inv_eq_left_inv y]
  exact Data.estimate h t valid pH nn positive.le

/-- Lemma 6.4.2. At any place of the stated kinds, the actual
Plücker inequalities and common output planes imply a uniform bound
on the inverse quotient. The columns defining a plane may be chosen
independently at each designated cut. One may take either multiplier
to be the identity without listing it in the finite set. -/
theorem quotient [CharZero K] (v : AbsoluteValue K ℝ)
    (place : IsNonarchimedean v ∨ ∃ e : K →+* ℂ, ∀ x, v x = ‖e x‖)
    (Γ F : Set (Mat K ι)) (s : ∀ X ∈ Γ, orthogonal X)
    (fin : F.Finite) (r : ∀ X ∈ F, orthogonal X) (pH : 1 ≤ H) (J : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ X ∈ padded Γ (insert 1 F), ∀ Y ∈ padded Γ (insert 1 F),
      Same v X Y H → Same v Y X H → (∀ k ∈ cuts v Γ, Planes v X Y k J) →
      peak v (Y⁻¹*X) ≤ M := by
  have h : Readable v := by
    rcases place with na|⟨e,he⟩
    · exact nonarchimedean na
    exact fun R _ => ⟨e.comp R.subtype,NormedField.toAbsoluteValue ℂ,fun x => (he x).symm⟩
  apply bound h s (fin.insert _) _ pH J
  rintro X (rfl|m)
  · simp [orthogonal]
  exact r X m

end CutOverlaps.PlaceSelect.Slopes
end
