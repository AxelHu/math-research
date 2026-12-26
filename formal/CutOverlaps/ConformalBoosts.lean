import CutOverlaps.ConformalAlgebra
import Mathlib.Topology.Instances.Matrix

/-! Separating a single dilation from a recurrent factor. A single
split axis and its translates generate all needed tangent directions. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

open Filter Topology

omit [Fintype ι] in
def withScale (u v : Col ι) (R : Op ι) (z : ℂ) : Op ι :=
  R + (z⁻¹ - 1) • vecMulVec u v + (z - 1) • vecMulVec v u

def boost (u v : Col ι) (z : ℂ) : Op ι := withScale u v 1 z

omit [Fintype ι] in
theorem scale_entry (u v : Col ι) (i j : ι) :
    Laurent (fun R : Op ι => fun z => withScale u v R z i j) := by
  let a := u i * v j
  let b := v i * u j
  let f := fun R : Op ι => R i j - a - b
  have hf : Continuous f := by dsimp only [f]; fun_prop
  refine ⟨1,_,Series.step (continuous_const (y := a)) (Series.step hf
    (Series.constant (continuous_const (y := b)))),?_⟩
  intro R z hz
  simp only [f,a,b,withScale,add_apply,smul_apply,smul_eq_mul,vecMulVec_apply]
  field_simp
  ring

variable {S : Set (Op ι)} {u v x y : Col ι}

omit [Fintype ι] in
theorem separate {R : ℕ → Op ι} {s : ℕ → ℂ} (r₀ : R 0 = 1)
    (recurs : ∀ k, ∃ φ : ℕ → ℕ, Tendsto (fun n => (R (φ n),s (φ n))) atTop (𝓝 (R k,0)))
    (nz : ∀ n, s n ≠ 0) (e : ∀ n, withScale u v (R n) (s n) ∈ S) :
    ∀ z : ℂ, z ≠ 0 → boost u v z ∈ closed S := by
  intro z ne p hp
  have h : Laurent (fun B => fun w => evalP p (withScale u v B w)) :=
    Laurent.poly (a := fun B w (j : ι × ι) => withScale u v B w j.1 j.2)
      p (fun _ => scale_entry ..)
  rw [boost,←r₀]
  exact h.separate recurs nz (fun n => hp _ (e n)) 0 z ne

omit [Fintype ι] in
theorem boost_one (u v : Col ι) : boost u v 1 = 1 := by simp [boost,withScale]

theorem boost_deriv (u v : Col ι) (i j : ι) :
    HasDerivAt (fun z => boost u v z i j) ((-1) * (skew u v * boost u v 1) i j) 1 := by
  let a := u i * v j
  let b := v i * u j
  have h := hasDerivAt_id' (1:ℂ)
  have e := ((hasDerivAt_const (1:ℂ) ((1:Op ι) i j)).add
    (((h.inv (by simp)).sub_const 1).mul_const a)).add ((h.sub_const 1).mul_const b)
  apply e.congr_deriv
  rw [boost_one,mul_one,skew]
  simp [a,b,vecMulVec_apply]
  ring

theorem conjugate {A : Op ι} (a : Aᵀ * A = 1) (u v : Col ι) (z : ℂ) :
    A * boost u v z * Aᵀ = boost (A *ᵥ u) (A *ᵥ v) z := by
  simp only [boost,withScale,mul_add,mul_one,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_vecMulVec,vecMulVec_mul,vecMul_transpose,mul_eq_one_comm.mp a]

theorem boost_tang (mul : ∀ {X Y}, X ∈ S → Y ∈ S → X*Y ∈ S)
    (h : ∀ z : ℂ, z ≠ 0 → boost u v z ∈ closed S) : v ∈ directions S u := by
  intro p hp X x
  have e : (fun z => evalP p (boost u v z * X)) =ᶠ[𝓝 (1:ℂ)] (fun _ => (0:ℂ)) := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with z hz
    exact closed_mul mul (h z hz) (subset_closed _ x) p hp
  have d := along (F := fun z => boost u v z * X)
    (append_deriv (F := boost u v) (boost_deriv u v) X) p
  have r := d.unique ((hasDerivAt_const (1:ℂ) (0:ℂ)).congr_of_eventuallyEq e)
  simpa only [boost_one,one_mul,neg_one_mul,neg_eq_zero] using r

theorem translate_poles (mul : ∀ {X Y}, X ∈ S → Y ∈ S → X*Y ∈ S)
    (h : ∀ z : ℂ, z ≠ 0 → boost u v z ∈ closed S)
    (hu : u ⬝ᵥ u = 0) (hv : v ⬝ᵥ v = 0) (e : u ⬝ᵥ v = 1)
    {A : Op ι} (x : A ∈ S) (a : Aᵀ * A = 1) : Poles S (A *ᵥ u) (A *ᵥ v) := by
  refine ⟨(preserve a ..).trans hu,(preserve a ..).trans hv,(preserve a ..).trans e,
    boost_tang mul ?_⟩
  intro z nz
  rw [←conjugate a]
  exact closed_action mul x a (h z nz)

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! Density from one split axis, two moving poles, and the linear
span of the positive orbit of the attracting pole. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

variable {S : Set (Op ι)} {u v x y : Col ι}

theorem orbit (mul : ∀ {X Y}, X ∈ S → Y ∈ S → X*Y ∈ S)
    (ort : ∀ A ∈ S, Aᵀ * A = 1)
    (h : ∀ z : ℂ, z ≠ 0 → boost u v z ∈ closed S)
    (hu : u ⬝ᵥ u = 0) (hv : v ⬝ᵥ v = 0) (e : u ⬝ᵥ v = 1)
    (fwd : ∀ A ∈ S, (A *ᵥ u) ⬝ᵥ v ≠ 0)
    (back : ∀ A ∈ S, (A *ᵥ v) ⬝ᵥ v ≠ 0 ∨ (A *ᵥ v) ⬝ᵥ u ≠ 0)
    (left : ∃ A ∈ S, (A *ᵥ u) ⬝ᵥ u ≠ 0)
    (right : ∃ A ∈ S, (A *ᵥ v) ⬝ᵥ v ≠ 0)
    (span : Submodule.span ℂ {x | ∃ A ∈ S, A *ᵥ u = x} = ⊤) :
    ∀ A, SO A → A ∈ closed S := by
  obtain ⟨A,a,au⟩ := left
  obtain ⟨B,b,bv⟩ := right
  have p : Poles S u v := ⟨hu,hv,e,boost_tang mul h⟩
  have t := ort A a
  have r : Aᵀᵀ * Aᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp t
  have q : Poles S (Aᵀ *ᵥ u) (Aᵀ *ᵥ v) := by
    refine ⟨(preserve r ..).trans hu,(preserve r ..).trans hv,(preserve r ..).trans e,
      boost_tang mul ?_⟩
    intro z nz
    rw [←conjugate r,transpose_transpose]
    exact closed_mul mul (closed_mul mul (closed_inv mul a t) (h z nz)) (subset_closed _ a)
  have cross (z : Col ι) : (Aᵀ *ᵥ z) ⬝ᵥ u = (A *ᵥ u) ⬝ᵥ z := by
    rw [←vecMul_transpose,transpose_transpose,←dotProduct_mulVec,dotProduct_comm]
  refine p.exhaust (p.witness (translate_poles mul h hu hv e b (ort B b)) (fwd B b) bv)
    (p.symm.witness q (by rw [cross]; exact au) (by rw [cross]; exact fwd A a))
    ?_ (closed_one mul a t)
  rw [eq_top_iff,←span]
  apply Submodule.span_mono
  rintro _ ⟨C,c,rfl⟩
  exact ⟨_,translate_poles mul h hu hv e c (ort C c),back C c⟩

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! Recurrence of an orthogonal matrix sequence with relatively
compact range. Only sequential compactness and subtraction of
exponents are used. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

open Filter Topology

theorem recurrent {R : ℕ → Op ι} (add : ∀ n m, R (n+m) = R n * R m)
    (ort : ∀ n, (R n)ᵀ * R n = 1) (b : ∃ U, IsCompact U ∧ ∀ n, R n ∈ U)
    {s : ℕ → ℂ} (small : Tendsto s atTop (𝓝 0)) :
    ∀ k, ∃ φ : ℕ → ℕ, Tendsto (fun n => (R (φ n),s (φ n))) atTop (𝓝 (R k,0)) := by
  letI : FirstCountableTopology (Op ι) := inferInstanceAs (FirstCountableTopology (ι → ι → ℂ))
  obtain ⟨U,hU,u⟩ := b
  obtain ⟨X,_,φ,hφ,t⟩ := hU.tendsto_subseq u
  have tr : Tendsto (fun n => (R (φ n))ᵀ) atTop (𝓝 Xᵀ) :=
    (continuous_id.matrix_transpose.tendsto _).comp t
  have e : Xᵀ * X = 1 := by
    apply tendsto_nhds_unique (tr.mul t)
    simpa only [Function.comp_apply,ort] using (tendsto_const_nhds (x := (1:Op ι))
      (f := (atTop : Filter ℕ)))
  let ψ := fun n => φ (n+n) - φ n
  have big : Tendsto ψ atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    exact Nat.le_sub_of_add_le (hφ.add_le_nat n n)
  have t₂ : Tendsto (fun n => R (φ (n+n))) atTop (𝓝 X) :=
    t.comp (tendsto_atTop_mono (f := id) (fun n => Nat.le_add_right n n) tendsto_id)
  have c : Tendsto (fun n => R (ψ n)) atTop (𝓝 1) := by
    rw [←e]
    apply (tr.mul t₂).congr'
    filter_upwards with n
    have m := hφ.monotone (Nat.le_add_right n n)
    have h : R (φ (n+n)) = R (φ n) * R (ψ n) := by
      rw [←add,show φ n + ψ n = φ (n+n) from Nat.add_sub_of_le m]
    change (R (φ n))ᵀ * R (φ (n+n)) = R (ψ n)
    rw [h,←Matrix.mul_assoc,ort,one_mul]
  intro k
  refine ⟨fun n => ψ n + k,?_⟩
  apply Tendsto.prodMk_nhds
  · simpa only [add,one_mul] using c.mul_const (R k)
  exact small.comp ((tendsto_add_atTop_nat k).comp big)

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! Passing to even orientation-preserving words, then to arbitrary
positive blocking, without using any index theorem for algebraic groups. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

variable {A : Type*} {f : A → Op ι}

theorem words_orth (h : ∀ i, (f i)ᵀ * f i = 1) (w : List A) :
    (read f w)ᵀ * read f w = 1 := by
  induction w with
  | nil => simp [read_nil]
  | cons i v ih =>
    rw [read_cons,transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (f i)ᵀ,h,one_mul,ih]

theorem words_mul {X Y : Op ι} (x : X ∈ Set.range (read f)) (y : Y ∈ Set.range (read f)) :
    X*Y ∈ Set.range (read f) := by
  obtain ⟨u,rfl⟩ := x
  obtain ⟨v,rfl⟩ := y
  exact ⟨u++v,read_append ..⟩

theorem det_poly (A : Op ι) :
    evalP (Matrix.of (fun i j : ι => (MvPolynomial.X (i,j) : Test ι))).det A = A.det := by
  rw [evalP,RingHom.map_det]
  congr 1
  ext i j
  simp

theorem select_sign (h : ∀ i, (f i)ᵀ * f i = 1)
    (z : ∀ X, SO X → X ∈ closed (Set.range (read f))) (p : Test ι)
    (hp : ∀ w : List A, SO (read f w) → evalP p (read f w) = 0) :
    ∀ X, SO X → evalP p X = 0 := by
  intro X x
  let d := (Matrix.of (fun i j : ι => (MvPolynomial.X (i,j) : Test ι))).det
  have e (Y : Op ι) : evalP (p * (d + 1)) Y = evalP p Y * (Y.det + 1) := by
    rw [←det_poly Y]
    simp only [evalP,d,map_mul,map_add,map_one]
  have a : vanish (Set.range (read f)) (p * (d + 1)) := by
    rintro Y ⟨w,rfl⟩
    rw [e]
    have t := words_orth h w
    have b := congrArg Matrix.det t
    rw [det_mul,det_transpose,det_one] at b
    have bs : (read f w).det ^ 2 = 1 := by rw [sq]; exact b
    rcases sq_eq_one_iff.mp bs with eq|eq
    · rw [hp w ⟨t,eq⟩,zero_mul]
    rw [eq,neg_add_cancel,mul_zero]
  have b := z X x _ a
  rw [e,x.2] at b
  exact (mul_eq_zero.mp b).resolve_right (by norm_num)

theorem oriented_dense (h : ∀ i, (f i)ᵀ * f i = 1)
    (z : ∀ X, SO X → X ∈ closed (Set.range (read f))) : ZDense (oriented f) := by
  intro p hp X x
  by_cases odd : ∃ w : List A, SO (read f w) ∧ ¬ 2 ∣ w.length
  · obtain ⟨w,m,hw⟩ := odd
    obtain ⟨q,e⟩ := (Param.id.mul (Param.const (read f w))).test p
    have t : ∀ Y, SO Y → evalP (p*q) Y = 0 := by
      apply select_sign h z
      intro v n
      rw [evalP,map_mul]
      apply mul_eq_zero.mpr
      by_cases hv : 2 ∣ v.length
      · exact Or.inl (hp _ _ ⟨hv,n,v,rfl,rfl⟩)
      right
      change evalP q (read f v) = 0
      rw [e]
      exact hp _ _ ⟨by rw [List.length_append]; omega,n.mul m,v++w,rfl,read_append ..⟩
    by_contra a
    let tests : Bool → Test ι := fun b => if b then p else q
    have good : ∀ i, ∃ Y, SO Y ∧ evalP (tests i) Y ≠ 0 := by
      rintro (_|_)
      · have s : SO (read f w)ᵀ := ⟨by rw [transpose_transpose]; exact mul_eq_one_comm.mp m.1,
          by rw [det_transpose,m.2]⟩
        refine ⟨_,x.mul s,?_⟩
        change evalP q _ ≠ 0
        rw [e,Matrix.mul_assoc,m.1,mul_one]
        exact a
      exact ⟨_,x,a⟩
    obtain ⟨Y,y,hY⟩ := simultaneous tests good Finset.univ
    have b := t Y y
    rw [evalP,map_mul] at b
    exact mul_ne_zero (hY true (Finset.mem_univ _)) (hY false (Finset.mem_univ _)) b
  apply select_sign h z p _ X x
  intro w m
  exact hp _ _ ⟨Classical.byContradiction fun nw => odd ⟨w,m,nw⟩,m,w,rfl,rfl⟩

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! Transitivity on the punctured complex null cone. Two reflections
suffice. Summing the coordinate reflections detects any nonzero
pairing in dimension greater than two. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

variable {S : Set (Op ι)} {u v x y : Col ι}

theorem reflect_cross (dim : 3 ≤ Fintype.card ι) (a : u ≠ 0) (b : v ≠ 0) :
    ∃ y : Col ι, y ⬝ᵥ y ≠ 0 ∧ (face y *ᵥ u) ⬝ᵥ v ≠ 0 := by
  by_contra! bad
  have z (i : ι) : u ⬝ᵥ v = 2 * (u i * v i) := by
    have t := bad _ (axis_ne i)
    rw [face_vec,axis_self,sub_dotProduct,smul_dotProduct,smul_eq_mul] at t
    simpa only [axis,single_dotProduct,one_mul,div_one,mul_assoc] using sub_eq_zero.mp t
  have c : u ⬝ᵥ v = 0 := by
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => z i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at e
    have not_two : (Fintype.card ι : ℂ) ≠ 2 := by
      exact_mod_cast (by omega : Fintype.card ι ≠ 2)
    exact (mul_eq_zero.mp (show ((Fintype.card ι : ℂ) - 2) * (u ⬝ᵥ v) = 0 by
      rw [sub_mul,sub_eq_zero]; exact e)).resolve_left (sub_ne_zero.mpr not_two)
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact a (funext h)
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact b (funext h)
  have prod (k : ι) : u k * v k = 0 := by
    apply (mul_eq_zero.mp ((z k).symm.trans c)).resolve_left
    norm_num
  have vi := (mul_eq_zero.mp (prod i)).resolve_left hi
  have uj := (mul_eq_zero.mp (prod j)).resolve_right hj
  have ne : i ≠ j := fun e => hi (e.symm ▸ uj)
  have n : (axis i + axis j) ⬝ᵥ (axis i + axis j) = 2 := by
    rw [add_dotProduct,dotProduct_add,dotProduct_add,axis_self,axis_self,axis_dot ne,axis_dot ne.symm]
    norm_num
  have t := bad _ (n.trans_ne (by norm_num))
  rw [face_vec,sub_dotProduct,c,smul_dotProduct,smul_eq_mul,n,add_dotProduct,add_dotProduct] at t
  simp [axis,uj,vi,hi,hj] at t

theorem transport_null (dim : 3 ≤ Fintype.card ι) (a : u ≠ 0) (b : v ≠ 0)
    (hu : u ⬝ᵥ u = 0) (hv : v ⬝ᵥ v = 0) : ∃ M, SO M ∧ M *ᵥ u = v := by
  obtain ⟨w,hw,e⟩ := reflect_cross dim a b
  let x := face w *ᵥ u
  have h : x ⬝ᵥ x = 0 := (preserve (show (face w)ᵀ * face w = 1 by
    rw [face_T,face_sq hw]) u u).trans hu
  have r : (x-v) ⬝ᵥ (x-v) = -2 * (x ⬝ᵥ v) := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,h,hv,dotProduct_comm v x]
    ring
  have nz : x ⬝ᵥ v ≠ 0 := e
  refine ⟨_,face_SO (r.trans_ne (mul_ne_zero (by norm_num) nz)) hw,?_⟩
  rw [←mulVec_mulVec]
  change face (x-v) *ᵥ x = _
  rw [face_vec,r,sub_dotProduct,h,dotProduct_comm v x]
  have m : (2:ℂ) / (-2*(x ⬝ᵥ v)) * (0 - x ⬝ᵥ v) = 1 := by field_simp; ring
  rw [m,one_smul,sub_sub_cancel]

end Axis
end CutOverlaps.PlaceSelect.Flags
end

/-! A single even word length detects every nonzero pairing.
Uniformity in both directions, including singular limits of normalized
rows, is needed for the derivative frame estimate. -/

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags
namespace Axis

open Escape

variable {ι : Type*} [Fintype ι]

variable {S : Set (Op ι)} {u v x y : Col ι}

def pairing (u v : Col ι) : Test ι :=
  ∑ i, ∑ j, C (u i) * MvPolynomial.X (i,j) * C (v j)

theorem pairing_deg (u v : Col ι) : (pairing u v).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,add_zero]
  exact (totalDegree_mul ..).trans (by simp)

theorem pairing_eval (u v : Col ι) (M : Op ι) :
    evalP (pairing u v) M = u ⬝ᵥ (M *ᵥ v) := by
  rw [pairing,evalP,map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change _ = u i * (∑ j, M i j * v j)
  simp only [map_sum,map_mul,eval_C,eval_X,Finset.mul_sum,mul_assoc]

theorem detects (dim : 3 ≤ Fintype.card ι) (a : u ≠ 0) (b : v ≠ 0) :
    ∃ M, SO M ∧ evalP (pairing u v) M ≠ 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  have nv : face (axis i) *ᵥ v ≠ 0 := by
    intro e
    have r := congrArg (fun x => face (axis i) *ᵥ x) e
    dsimp only at r
    rw [mulVec_mulVec,face_sq (axis_ne i),one_mulVec,mulVec_zero] at r
    exact b r
  obtain ⟨y,hy,t⟩ := reflect_cross dim nv a
  refine ⟨_,face_SO hy (axis_ne i),?_⟩
  rw [pairing_eval,←mulVec_mulVec,dotProduct_comm]
  exact t

theorem mixed {A : Type*} {f : A → Op ι} (dim : 3 ≤ Fintype.card ι)
    (h : Dense f 2) :
    ∃ N, ∀ n ≥ N, 2 ∣ n → ∀ x y : Col ι, x ≠ 0 → y ≠ 0 →
      ∃ w : List A, w.length = n ∧ x ⬝ᵥ (read f w *ᵥ y) ≠ 0 := by
  obtain ⟨N,g⟩ := h 1 1
  refine ⟨N,?_⟩
  intro n hn en x y hx hy
  obtain ⟨w,l,_,p⟩ := g n hn en (fun _ => pairing x y)
    (fun _ => pairing_deg x y) (fun _ => detects dim hx hy)
  exact ⟨w,l,(pairing_eval x y _).symm.trans_ne (p 0)⟩

end Axis
end CutOverlaps.PlaceSelect.Flags
end
