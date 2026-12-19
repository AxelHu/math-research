import Mathlib.Tactic.LinearCombination
import SemifieldMarkers.SquareMovement

namespace SemifieldMarkers.RectangularPencil

open MvPolynomial SemifieldMarkers.PencilDegrees
open scoped Classical

variable {k : Type*} [Field k] [Fintype k]

/-- A nonzero determinant of a restricted minor has degree below
that of the irreducible full pencil, so an n-bounded numerator
that survives both must be a scalar multiple of the pencil. -/
theorem low_minor_forces_constant {r n : ℕ} {D E N R : MvPolynomial (Fin r) k}
    (hD : D.IsHomogeneous n) (hD0 : D ≠ 0) (hRoots : ∀ x, eval x D=0 ↔ x=0)
    (hr : n < 2*r) (hE : E.totalDegree < n) (hE0 : E ≠ 0)
    (hN : N.totalDegree ≤ n) (he : E*N = D*R) :
    ∃ a : k, N = C a * D := by
  by_cases hN0 : N=0
  · exact ⟨0,by simp [hN0]⟩
  have hPrime := SemifieldMarkers.anisotropic_prime hD hD0 hRoots (by simpa using hr)
  have hDvd : D ∣ N := by
    rcases hPrime.dvd_mul.mp (show D ∣ E*N from ⟨R,he⟩) with hd|hd
    · have hh := totalDegree_le_of_dvd_of_isDomain hd hE0
      rw [hD.totalDegree hD0] at hh
      exact (hE.not_ge hh).elim
    · exact hd
  obtain ⟨A,hA⟩ := hDvd
  have hA0 : A≠0 := by
    intro hh
    apply hN0
    rw [hA,hh,mul_zero]
  rw [hA,totalDegree_mul_of_isDomain hD0 hA0,hD.totalDegree hD0] at hN
  have hAd : A.totalDegree=0 := by omega
  refine ⟨A.constantCoeff,hA.trans ?_⟩
  exact (congrArg (fun z => D*z) (totalDegree_eq_zero_iff_eq_C.mp hAd)).trans (mul_comm _ _)


open Finset
open scoped BigOperators

variable {r n : ℕ}

noncomputable def projectedMinor
    (Q : Matrix (Fin n) (Fin (n+1)) k)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) k) :=
  (Q.map (C : k →+* MvPolynomial (Fin r) k) * M).submatrix id Fin.castSucc

omit [Fintype k] in
theorem projectedMinor_degree
    (Q : Matrix (Fin n) (Fin (n+1)) k)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1) :
    ∀ i j, (projectedMinor Q M i j).totalDegree ≤ 1 := by
  intro i j
  unfold projectedMinor
  rw [Matrix.submatrix_apply,Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro l _
  exact (totalDegree_mul _ _).trans (by simpa only [Matrix.map_apply,totalDegree_C,zero_add] using (hM l j.castSucc))

omit [Fintype k] in
theorem projectedMinor_eval
    (Q : Matrix (Fin n) (Fin (n+1)) k)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k))
    (x : Fin r → k) :
    (eval x).mapMatrix (projectedMinor Q M) =
        (Q * (eval x).mapMatrix M).submatrix id Fin.castSucc := by
  ext i j
  simp only [projectedMinor,RingHom.mapMatrix_apply,Matrix.submatrix_apply,Matrix.mul_apply,
    id_eq,Matrix.map_apply,map_sum,map_mul,eval_C]

omit [Fintype k] in
theorem projectedMinor_has_point
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k))
    (x : Fin r → k) (h : eval x M.det ≠ 0) :
    ∃ Q : Matrix (Fin n) (Fin (n+1)) k, eval x (projectedMinor Q M).det=1 := by
  let E := (eval x).mapMatrix M
  have he : IsUnit E.det := isUnit_iff_ne_zero.mpr (by change ((eval x).mapMatrix M).det ≠ 0; rw [← RingHom.map_det]; exact h)
  let Q := E⁻¹.submatrix Fin.castSucc id
  have hQ (i : Fin n) (j : Fin (n+1)) :
      (Q*E) i j = (E⁻¹*E) i.castSucc j := by
    simp [Q,Matrix.mul_apply]
  have hEq : (Q*E).submatrix id Fin.castSucc = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply,id_eq,hQ,Matrix.nonsing_inv_mul _ he,Matrix.one_apply,
      Fin.castSucc_inj]
  use Q
  rw [RingHom.map_det,projectedMinor_eval,hEq,Matrix.det_one]

omit [Fintype k] in
/-- In the kernel hyperplane (last coordinate zero), the projected
square system supplies a second denominator without dividing by it
at any finite-field evaluation. -/
theorem minor_cross_identity
    (Q : Matrix (Fin n) (Fin (n+1)) k)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k))
    (v b : Fin (n+1) → MvPolynomial (Fin r) k)
    (D : MvPolynomial (Fin r) k)
    (hz : v (Fin.last n) = 0) (h : M.mulVec v = D • b)
    (i : Fin n) :
    ∃ R, (projectedMinor Q M).det * v i.castSucc = D*R := by
  let Qp := Q.map (C : k →+* MvPolynomial (Fin r) k)
  let N := projectedMinor Q M
  have hR :
      N.mulVec (fun j => v j.castSucc) = D • Qp.mulVec b := by
    calc
      _ = (Qp*M).mulVec v := by
        funext i
        unfold N projectedMinor Matrix.mulVec dotProduct
        rw [Fin.sum_univ_castSucc]
        simp only [Matrix.submatrix_apply,id_eq,hz,mul_zero,add_zero,Qp]
      _ = _ := by rw [← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul]
  have hC := congrArg (fun z => N.adjugate.mulVec z) hR
  simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_smul] at hC
  have hh := congrFun hC i
  exact ⟨((N.adjugate*Qp).mulVec b) i,hh⟩


theorem zero_of_off_origin {r : ℕ} (hr : 0 < r)
    (P : MvPolynomial (Fin r) k) (hd : P.totalDegree+1 < Fintype.card k)
    (h : ∀ x, x ≠ 0 → eval x P=0) : P=0 := by
  classical
  by_contra hp
  let S := (univ : Finset (Fin r → k)).erase 0
  have he : S ⊆ univ.filter (fun x => eval x P=0) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨mem_univ _,h x (ne_of_mem_erase hx)⟩
  have ht := (card_le_card he).trans (SemifieldMarkers.CorrelationTools.roots_count hr P hp)
  let q := Fintype.card k
  have hQ : S.card = q^r-1 := by simp [S,q,Fintype.card_fin]
  rw [hQ] at ht
  have hpw : q^r = q^(r-1)*q := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ r from hr),pow_succ]
  have hQ1 : 0 < q^(r-1) := pow_pos Fintype.card_pos _
  have hl : (q-1)*q^(r-1) ≤ q^r-1 := by
    by_cases hq : q=0
    · simp [hq]
    rw [Nat.sub_mul,one_mul,hpw,mul_comm q (q^(r-1))]
    omega
  have hh := Nat.le_of_mul_le_mul_right (hl.trans ht) hQ1
  omega

/-- A constant last coordinate of an inverse-pencil image forces
every coordinate to be constant. The restricted determinant is
generated here by projecting from the inverse at a single nonzero
direction. It never needs to be uniformly nonvanishing. -/
theorem rectangular_constant {r n : ℕ} (hr : 0 < r) (hn : n+1 < 2*r)
    (hlarge : n+2 < Fintype.card k)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k))
    (hM : ∀ i j, (M i j).IsHomogeneous 1)
    (hD : ∀ x, eval x M.det=0 ↔ x=0)
    (x₀ : Fin r → k) (hx₀ : x₀ ≠ 0)
    (b : Fin (n+1) → MvPolynomial (Fin r) k)
    (hB : ∀ i, (b i).totalDegree ≤ 1)
    (a : k)
    (hA : ∀ x, x≠0 → eval x ((M.adjugate.mulVec b) (Fin.last n)) / eval x M.det=a) :
    ∃ z : Fin (n+1) → k, ∀ x, x≠0 →
      (fun i => eval x ((M.adjugate.mulVec b) i) / eval x M.det) = z := by
  classical
  let D := M.det
  let U := M.adjugate.mulVec b
  let z₀ (i : Fin (n+1)) : MvPolynomial (Fin r) k := if i=Fin.last n then C a else 0
  let v := U-D • z₀
  have hDN (x) (hx : x≠0) : eval x D≠0 := fun h => hx ((hD x).1 h)
  have hD0 : D≠0 := fun h => hDN x₀ hx₀ (by rw [h,map_zero])
  have hDj := det_homogeneous M hM
  have hMD : ∀ i j, (M i j).totalDegree ≤ 1 := fun i j => (hM i j).totalDegree_le
  have hNc : ∀ i, (z₀ i).totalDegree = 0 := by intro i; unfold z₀; split_ifs <;> simp
  have hV (i) : (v i).totalDegree ≤ n+1 := by
    change (U i - (D*z₀ i)).totalDegree ≤ _
    exact (totalDegree_sub _ _).trans (max_le (cramer_degree M b hMD hB i)
      ((totalDegree_mul _ _).trans (by rw [hNc,add_zero]; exact hDj.totalDegree_le)))
  have hV0 : v (Fin.last n)=0 := by
    apply zero_of_off_origin hr _ ((Nat.add_le_add_right (hV _) 1).trans_lt (by simpa [Nat.add_assoc] using hlarge))
    intro x hx
    change eval x (U (Fin.last n)-D*z₀ (Fin.last n))=0
    rw [map_sub,map_mul]
    simp only [z₀,if_pos rfl,eval_C]
    rw [sub_eq_zero,mul_comm]
    exact (div_eq_iff (hDN x hx)).mp (hA x hx)
  have hv : M.mulVec v = D • (b-M.mulVec z₀) := by
    change M.mulVec (M.adjugate.mulVec b-D • z₀) = _
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,
      Matrix.one_mulVec,Matrix.mulVec_smul,smul_sub]
  obtain ⟨Q,hQ⟩ := projectedMinor_has_point M x₀ (hDN x₀ hx₀)
  let E := (projectedMinor Q M).det
  have hE0 : E ≠ 0 := by
    intro hz
    change eval x₀ E=1 at hQ
    rw [hz,map_zero] at hQ
    exact zero_ne_one hQ
  have hEv : E.totalDegree < n+1 :=
    (det_degree _ (projectedMinor_degree Q M hMD)).trans_lt (Nat.lt_succ_self n)
  have hScalar (i : Fin (n+1)) : ∃ c : k, v i=C c*D := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨0,by simp [hV0]⟩
    obtain ⟨R,hR⟩ := minor_cross_identity Q M v _ D hV0 hv j
    exact low_minor_forces_constant hDj hD0 hD hn hEv hE0 (hV j.castSucc) hR
  choose c hc using hScalar
  refine ⟨fun i => c i+eval x₀ (z₀ i),?_⟩
  intro x hx
  funext i
  have hEval : eval x (z₀ i) = eval x₀ (z₀ i) := by unfold z₀; split_ifs <;> simp
  have h := congrArg (eval x) (hc i)
  change eval x (U i-D*z₀ i) = eval x (C (c i)*D) at h
  simp only [map_sub,map_mul,eval_C,hEval] at h
  apply (div_eq_iff (hDN x hx)).2
  change eval x (U i) = _
  rw [add_mul]
  linear_combination h


/-- If the underlying inverse family is not constant, its last
coordinate moves. The contrapositive is the restricted-minor
step. In the paper, the no-fixed-family premise follows from
the pairing obstruction under r + m > n. -/
theorem rectangular_movement {r n : ℕ} {Y : Type*}
    (hr : 0 < r) (hn : n+1 < 2*r) (hlarge : n+2 < Fintype.card k)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k))
    (hM : ∀ i j, (M i j).IsHomogeneous 1)
    (hD : ∀ x, eval x M.det=0 ↔ x=0)
    (x₀ : Fin r → k) (hx₀ : x₀ ≠ 0)
    (b : Y → Fin (n+1) → MvPolynomial (Fin r) k)
    (hB : ∀ y i, (b y i).totalDegree ≤ 1)
    (g : (Fin r → k) → Y → Fin (n+1) → k)
    (hg : ∀ x, x≠0 → ∀ y, ((eval x).mapMatrix M).mulVec (g x y) = fun i => eval x (b y i))
    (hMove : ∃ y x, x≠0 ∧ g x y ≠ g x₀ y) :
    ∃ y x, x≠0 ∧ g x y (Fin.last n) ≠ g x₀ y (Fin.last n) := by
  by_contra! hConst
  have hC (x) (hx : x≠0) (y) (i) :
      eval x ((M.adjugate.mulVec (b y)) i) / eval x M.det = g x y i :=
    cramer_eval M (b y) x (g x y) (fun h => hx ((hD x).1 h)) (hg x hx y) i
  obtain ⟨y,x,hx,hDiff⟩ := hMove
  obtain ⟨v,hv⟩ := rectangular_constant hr hn hlarge M hM hD x₀ hx₀ (b y) (hB y)
    (g x₀ y (Fin.last n)) (fun z hz => (hC z hz y _).trans (hConst y z hz))
  have hEval (z) (hz : z≠0) : g z y = v := by
    funext i
    exact (hC z hz y i).symm.trans (congrFun (hv z hz) i)
  exact hDiff ((hEval x hx).trans (hEval x₀ hx₀).symm)

end SemifieldMarkers.RectangularPencil
