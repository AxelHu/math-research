import SemifieldMarkers.MovementEnds
import Mathlib.Algebra.Polynomial.Roots
import SemifieldMarkers.PencilDegrees
import SemifieldMarkers.CorrelationTools

namespace SemifieldMarkers.SquareMovement

open MvPolynomial
open scoped Classical

variable {k : Type*} [Field k] [Fintype k]

theorem zero_of_all_evaluations {r : ℕ} (hr : 0 < r)
    (P : MvPolynomial (Fin r) k) (hd : P.totalDegree < Fintype.card k)
    (he : ∀ x : Fin r → k, eval x P = 0) : P=0 := by
  by_contra hP
  have ht := CorrelationTools.roots_count hr P hP
  simp only [he,Finset.filter_true,Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at ht
  have hp : Fintype.card k ^ r = Fintype.card k ^ (r-1)*Fintype.card k := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ r from hr),pow_succ]
  rw [hp,mul_comm P.totalDegree] at ht
  exact hd.not_ge (Nat.le_of_mul_le_mul_left ht (pow_pos Fintype.card_pos _))

theorem crossing_polynomial_eq {r : ℕ} (hr : 0 < r)
    (D E R S : MvPolynomial (Fin r) k) (j : ℕ) (hj : 0 < j)
    (hD0 : eval 0 D=0) (hE0 : eval 0 E=0)
    (hD : ∀ x, x ≠ 0 → eval x D ≠ 0) (hE : ∀ x, x ≠ 0 → eval x E ≠ 0)
    (hDeg : (E^j*R-D^j*S).totalDegree < Fintype.card k)
    (hEq : ∀ x, x ≠ 0 → eval x R / (eval x D)^j = eval x S / (eval x E)^j) :
    E^j*R=D^j*S := by
  apply sub_eq_zero.mp
  apply zero_of_all_evaluations hr _ hDeg
  intro x
  by_cases h0 : x=0
  · rw [h0,map_sub,map_mul,map_mul,map_pow,map_pow,hD0,hE0,zero_pow hj.ne',
      zero_mul,zero_mul,sub_self]
  · simp only [map_sub,map_mul,map_pow,sub_eq_zero]
    have heq := (div_eq_div_iff (pow_ne_zero _ (hD x h0)) (pow_ne_zero _ (hE x h0))).mp
      (hEq x h0)
    simpa only [mul_comm] using heq

open SemifieldMarkers.PencilDegrees

/-- Finite-field square movement with an actual homogeneous filter.
The Cramer input vectors are kept explicit: R is the upper inverse
on a vector in the smaller image; S is the smaller inverse followed
by the fixed reference midpoint. The polynomial identity is derived
from the finite evaluations, not assumed. The degree condition is
harmless in the large-field regime of the paper. -/
theorem square_homogeneous_movement {r n m j : ℕ} {Y W : Type*}
    (hr0 : 0 < r) (hn0 : 0 < n) (hj : 0 < j) (hn : n < 2*r) (hm : m < n)
    (hlarge : j*(n+m) < Fintype.card k)
    (P : MvPolynomial (Fin n) k) (hP : P.IsHomogeneous j) (hP0 : P ≠ 0)
    (D E : MvPolynomial (Fin r) k)
    (hD : D.IsHomogeneous n) (hD0 : D ≠ 0)
    (hRoots : ∀ x, eval x D=0 ↔ x=0)
    (hE : E.IsHomogeneous m) (hE0 : E ≠ 0)
    (hEOrigins : eval 0 E=0) (hElive : ∀ x, x≠0 → eval x E≠0)
    (g : (Fin r → k) → Y → (Fin n → k))
    (N T : W → Fin n → MvPolynomial (Fin r) k)
    (hN : ∀ w i, (N w i).totalDegree ≤ n-1)
    (hT : ∀ w i, (T w i).totalDegree ≤ m-1)
    (x₀ : Fin r → k) (hx₀ : x₀ ≠ 0)
    (solves : ∀ x, x≠0 → ∀ w, ∃ y,
      g x y = (fun i => eval x (N w i) / eval x D) ∧
      g x₀ y = (fun i => eval x (T w i) / eval x E))
    (covers : ∀ z : Fin n → k, ∃ x w, x≠0 ∧ z=(fun i => eval x (N w i) / eval x D)) :
    ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧ eval (g x₁ y) P ≠ eval (g x₂ y) P := by
  classical
  by_contra! hs
  have hDy (x) (hx : x≠0) : eval x D ≠ 0 := fun hz => hx ((hRoots x).mp hz)
  have hDE : D.totalDegree=n := hD.totalDegree hD0
  have hEE : E.totalDegree=m := hE.totalDegree hE0
  have hclearDegree (j0 : ℕ) (N0 : Fin n → MvPolynomial (Fin r) k)
      (D0 : MvPolynomial (Fin r) k) (h0 : ∀ i, (N0 i).totalDegree ≤ j0) :
      (clearCompose P N0 D0 j).totalDegree ≤ j*j0 := by
    rw [clear_homogeneous_independent P N0 D0 1 j hP]
    exact clear_compose_degree P N0 1 j j0 hP.totalDegree_le (by simp) h0
  have hVan (w : W) : clearCompose P (N w) D j = 0 := by
    let R := clearCompose P (N w) D j
    let S := clearCompose P (T w) E j
    have hR : R.totalDegree ≤ j*(n-1) := hclearDegree _ _ _ (hN w)
    have hS : S.totalDegree ≤ j*(m-1) := hclearDegree _ _ _ (hT w)
    have hED : (E^j).totalDegree ≤ j*m := by rw [SemifieldMarkers.totalDegree_power hE0,hEE]
    have hDD : (D^j).totalDegree ≤ j*n := by rw [SemifieldMarkers.totalDegree_power hD0,hDE]
    have hcross : (E^j*R-D^j*S).totalDegree < Fintype.card k := by
      refine (totalDegree_sub _ _).trans_lt ?_
      apply lt_of_le_of_lt _ hlarge
      apply max_le
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add hED hR).trans
          (by rw [← Nat.mul_add,mul_comm j (m+(n-1)),add_comm m (n-1),mul_comm (n-1+m) j]
              exact Nat.mul_le_mul_left _ (by omega)))
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add hDD hS).trans
          (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)))
    have hSame (x) (hx : x≠0) : eval x R / (eval x D)^j = eval x S / (eval x E)^j := by
      obtain ⟨y,hy,hy₀⟩ := solves x hx w
      have hRv := clear_compose_eval P (N w) D j hP.totalDegree_le x (hDy x hx)
      have hSv := clear_compose_eval P (T w) E j hP.totalDegree_le x (hElive x hx)
      change eval x (clearCompose P (N w) D j) / (eval x D)^j =
        eval x (clearCompose P (T w) E j) / (eval x E)^j
      rw [hRv,hSv,← hy,← hy₀,mul_comm ((eval x D)^j),mul_comm ((eval x E)^j),
        mul_div_cancel_right₀ _ (pow_ne_zero _ (hDy x hx)),
        mul_div_cancel_right₀ _ (pow_ne_zero _ (hElive x hx))]
      exact hs y x x₀ hx hx₀
    have hIdentity := crossing_polynomial_eq hr0 D E R S j hj ((hRoots 0).2 rfl)
      hEOrigins hDy hElive hcross hSame
    exact clear_homogeneous_cancellation P (N w) D E S hj hP hD hD0 hRoots
      (by simpa using hn) hn0 hE0 (hEE ▸ hm) (hN w) hIdentity
  have hAll (z : Fin n → k) : eval z P = 0 := by
    obtain ⟨x,w,hx,hz⟩ := covers z
    have hs0 := clear_compose_eval P (N w) D j hP.totalDegree_le x (hDy x hx)
    rw [hVan w,map_zero,← hz] at hs0
    exact (mul_eq_zero.mp hs0.symm).resolve_left (pow_ne_zero _ (hDy x hx))
  have hdeg : P.totalDegree < Fintype.card k := hP.totalDegree_le.trans_lt
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < n+m)).trans_lt hlarge)
  exact hP0 (zero_of_all_evaluations hn0 P hdeg hAll)


open Finset
open scoped BigOperators

omit [Fintype k] in
private theorem constant_cramer_degree {s r : ℕ}
    (M : Matrix (Fin (s+1)) (Fin (s+1)) (MvPolynomial (Fin r) k))
    (h : ∀ i j, (M i j).IsHomogeneous 1) (u : Fin (s+1) → k) (i : Fin (s+1)) :
    ((M.adjugate.mulVec (fun j => C (u j))) i).totalDegree ≤ s := by
  unfold Matrix.mulVec dotProduct
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans
    (by simpa only [totalDegree_C,add_zero] using
      (adjugate_degree M (fun i j => (h i j).totalDegree_le) i j))

omit [Fintype k] in
private theorem constant_matrix_degree {a b r : ℕ}
    (L : Matrix (Fin a) (Fin b) k) (N : Fin b → MvPolynomial (Fin r) k)
    (d : ℕ) (h : ∀ i, (N i).totalDegree ≤ d) (i : Fin a) :
    (((L.map (C : k →+* MvPolynomial (Fin r) k)).mulVec N) i).totalDegree ≤ d := by
  unfold Matrix.mulVec dotProduct
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simpa only [Matrix.map_apply,totalDegree_C,zero_add] using h j)

omit [Fintype k] in
private theorem mulVec_div_right {a b : ℕ}
    (L : Matrix (Fin a) (Fin b) k) (u : Fin b → k) (d : k) (i : Fin a) :
    (L.mulVec (fun j => u j / d)) i = (L.mulVec u) i / d := by
  unfold Matrix.mulVec dotProduct
  simp only [div_eq_mul_inv,mul_assoc,Finset.sum_mul]

/-- Matrix form of the square-pencil step. The lower parameter
is chosen by solving its own nonsingular system, so neither the
rational identity nor the vectors of numerators are hypotheses. -/
theorem square_matrix_movement {r s t j : ℕ}
    (hr : 0 < r) (hj : 0 < j) (hn : s+1 < 2*r) (hm : t < s)
    (hlarge : j*(s+1+(t+1)) < Fintype.card k)
    (P : MvPolynomial (Fin (s+1)) k) (hP : P.IsHomogeneous j) (hP0 : P ≠ 0)
    (M : Matrix (Fin (s+1)) (Fin (s+1)) (MvPolynomial (Fin r) k))
    (F : Matrix (Fin (t+1)) (Fin (t+1)) (MvPolynomial (Fin r) k))
    (hM : ∀ i j, (M i j).IsHomogeneous 1)
    (hF : ∀ i j, (F i j).IsHomogeneous 1)
    (hD : ∀ x, eval x M.det=0 ↔ x=0) (hE : ∀ x, eval x F.det=0 ↔ x=0)
    (L : Matrix (Fin (s+1)) (Fin (t+1)) k)
    (A : (Fin r → k) → Matrix (Fin (s+1)) (Fin (t+1)) k)
    (hA : ∀ x, x≠0 → ∀ y,
      ((eval x).mapMatrix M).mulVec ((A x).mulVec y) =
        L.mulVec (((eval x).mapMatrix F).mulVec y))
    (x₀ : Fin r → k) (hx₀ : x₀ ≠ 0)
    (covers : ∀ z : Fin (s+1) → k, ∃ x w, x≠0 ∧
      ((eval x).mapMatrix M).mulVec z = L.mulVec w) :
    ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧
      eval ((A x₁).mulVec y) P ≠ eval ((A x₂).mulVec y) P := by
  let N (w : Fin (t+1) → k) := M.adjugate.mulVec (fun i => C ((L.mulVec w) i))
  let B (w : Fin (t+1) → k) := F.adjugate.mulVec (fun i => C (w i))
  let T (w : Fin (t+1) → k) :=
    ((A x₀).map (C : k →+* MvPolynomial (Fin r) k)).mulVec (B w)
  have hDNZ : ∀ x, x≠0 → eval x M.det≠0 := fun x hx h => hx ((hD x).1 h)
  have hENZ : ∀ x, x≠0 → eval x F.det≠0 := fun x hx h => hx ((hE x).1 h)
  have hd0 : M.det ≠ 0 := fun h => hDNZ x₀ hx₀ (by rw [h,map_zero])
  have he0 : F.det ≠ 0 := fun h => hENZ x₀ hx₀ (by rw [h,map_zero])
  have hCramM (x : Fin r → k) (hx : x≠0) (z : Fin (s+1) → k) (w : Fin (t+1) → k)
      (h : ((eval x).mapMatrix M).mulVec z = L.mulVec w) :
      z = fun i => eval x (N w i) / eval x M.det := by
    funext i
    symm
    exact cramer_eval M _ x z (hDNZ x hx) (by simpa only [eval_C] using h) i
  refine square_homogeneous_movement hr (by omega) hj hn (by omega) hlarge
    P hP hP0 M.det F.det (det_homogeneous M hM) hd0 hD
    (det_homogeneous F hF) he0 ((hE 0).2 rfl) hENZ
    (fun x y => (A x).mulVec y) N T ?_ ?_ x₀ hx₀ ?_ ?_
  · exact fun w i => by simpa only [Nat.add_sub_cancel] using constant_cramer_degree M hM (L.mulVec w) i
  · intro w i
    simpa only [Nat.add_sub_cancel] using constant_matrix_degree (A x₀) (B w) t
      (constant_cramer_degree F hF w) i
  · intro x hx w
    let K := (eval x).mapMatrix F
    have hK : IsUnit K.det := isUnit_iff_ne_zero.mpr (by rw [← RingHom.map_det]; exact hENZ x hx)
    let y := K⁻¹.mulVec w
    have hy : K.mulVec y=w := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec]
    have hCramF : y=fun i => eval x (B w i) / eval x F.det := by
      funext i
      symm
      exact cramer_eval F _ x y (hENZ x hx) (by simpa only [eval_C] using hy) i
    refine ⟨y,hCramM x hx _ w (by rw [hA x hx,hy]),?_⟩
    funext i
    change ((A x₀).mulVec y) i = eval x (T w i) / eval x F.det
    rw [hCramF,mulVec_div_right]
    unfold T
    congr 1
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,eval_C]
  · intro z
    obtain ⟨x,w,hx,hz⟩ := covers z
    exact ⟨x,w,hx,hCramM x hx z w hz⟩


section TopComponent

omit [Fintype k] in
private theorem coeff_at_sum_degree {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial k) (e : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ e i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (f i).coeff (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self i s)
    have hp := (Polynomial.natDegree_prod_le s f).trans (Finset.sum_le_sum h')
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Polynomial.coeff_mul_add_eq_of_natDegree_le hi' hp, ih h']

open Polynomial in
noncomputable def lineSubst {ι : Type*} (P : MvPolynomial ι k) (v b : ι → k) : Polynomial k :=
  eval₂ Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.C (v i)*Polynomial.X) P

omit [Fintype k] in
theorem line_eval {ι : Type*} (P : MvPolynomial ι k) (v b : ι → k) (z : k) :
    (lineSubst P v b).eval z = eval (fun i => b i + v i*z) P := by
  change Polynomial.evalRingHom z (lineSubst P v b) = _
  rw [lineSubst,eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    simp

omit [Fintype k] in
private theorem line_monomial {ι : Type*} (v b : ι → k) (e : ι →₀ ℕ) (a : k) :
    (lineSubst (monomial e a) v b).natDegree ≤ e.degree ∧
    (lineSubst (monomial e a) v b).coeff e.degree = eval v (monomial e a) := by
  classical
  let L (i : ι) := Polynomial.C (b i) + Polynomial.C (v i)*Polynomial.X
  have hL (i : ι) : (L i).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hc (i : ι) : (L i).coeff 1 = v i := by
    simp [L,Polynomial.coeff_C]
  have hLpow (i : ι) : (L i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hL i)
  have hsum : ∑ i ∈ e.support, e i = e.degree := by
    exact (Finsupp.degree_apply e).symm
  change (eval₂ Polynomial.C L (monomial e a)).natDegree ≤ e.degree ∧ _
  simp only [eval₂_monomial,Finsupp.prod]
  constructor
  · apply (Polynomial.natDegree_mul_le).trans
    simp only [Polynomial.natDegree_C,zero_add,← hsum]
    exact (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun i _ => hLpow i))
  · change (eval₂ Polynomial.C L (monomial e a)).coeff e.degree = _
    rw [eval₂_monomial,Polynomial.coeff_C_mul,← hsum]
    rw [Finsupp.prod,coeff_at_sum_degree _ _ _ (fun i _ => hLpow i)]
    simp only [eval_monomial,Finsupp.prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simpa only [Nat.mul_one,hc] using (Polynomial.coeff_pow_of_natDegree_le (m := e i) (hL i))

omit [Fintype k] in
theorem line_degree_and_top {ι : Type*} (P : MvPolynomial ι k) (v b : ι → k) (d : ℕ)
    (hd : P.totalDegree ≤ d) :
    (lineSubst P v b).natDegree ≤ d ∧
    (lineSubst P v b).coeff d = eval v (homogeneousComponent d P) := by
  classical
  have hS : lineSubst P v b =
      ∑ e ∈ P.support, lineSubst (monomial e (P.coeff e)) v b := by
    unfold lineSubst
    conv_lhs => rw [P.as_sum]
    rw [eval₂_sum]
  rw [hS]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro e he
    exact (line_monomial v b e (P.coeff e)).1.trans ((le_totalDegree he).trans hd)
  · rw [Polynomial.finset_sum_coeff,homogeneousComponent_apply,map_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    split_ifs with hh
    · simpa only [hh] using (line_monomial v b e (P.coeff e)).2
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact (line_monomial v b e (P.coeff e)).1.trans_lt
        (lt_of_le_of_ne ((le_totalDegree he).trans hd) hh)

/-- A change in the top homogeneous component survives all fixed affine
shifts: some pair of scalings of the same centre distinguishes the phases. -/
theorem affine_motion_from_top {n d : ℕ} (P : MvPolynomial (Fin n) k)
    (hd : P.totalDegree ≤ d) (hd0 : 0 < d) (hq : d < Fintype.card k)
    (v₁ v₂ b₁ b₂ : Fin n → k)
    (hm : eval v₁ (homogeneousComponent d P) ≠ eval v₂ (homogeneousComponent d P)) :
    ∃ z : k, eval (fun i => b₁ i + v₁ i*z) P - eval b₁ P ≠
               eval (fun i => b₂ i + v₂ i*z) P - eval b₂ P := by
  classical
  by_contra! hall
  let W₁ := lineSubst P v₁ b₁ - Polynomial.C (eval b₁ P)
  let W₂ := lineSubst P v₂ b₂ - Polynomial.C (eval b₂ P)
  have hW (v b : Fin n → k) :
      (lineSubst P v b - Polynomial.C (eval b P)).natDegree ≤ d := by
    simpa only [max_self] using
      Polynomial.natDegree_sub_le_of_le (line_degree_and_top P v b d hd).1
        ((Polynomial.natDegree_C (eval b P)).le.trans (Nat.zero_le d))
  have hh : W₁ = W₂ := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : k => x) Function.injective_id
    · intro z
      simpa only [W₁,W₂,Polynomial.eval_sub,Polynomial.eval_C,line_eval] using hall z
    · exact (max_le (hW _ _) (hW _ _)).trans_lt hq
  have hcoeff (v b : Fin n → k) :
      (lineSubst P v b - Polynomial.C (eval b P)).coeff d =
        eval v (homogeneousComponent d P) := by
    rw [Polynomial.coeff_sub,Polynomial.coeff_C_ne_zero hd0.ne',sub_zero]
    exact (line_degree_and_top P v b d hd).2
  apply hm
  rw [← hcoeff v₁ b₁,← hcoeff v₂ b₂]
  exact congrArg (fun q : Polynomial k => q.coeff d) hh

end TopComponent


omit [Fintype k] in
theorem top_nonzero {n : ℕ} (P : MvPolynomial (Fin n) k)
    (hd : 0 < P.totalDegree) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  have hP : P ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨e,he,ht⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hP)
    (fun e : Fin n →₀ ℕ => e.sum (fun _ a => a))
  change P.totalDegree = e.degree at ht
  intro h
  have hc := congrArg (coeff e) h
  rw [coeff_homogeneousComponent,if_pos ht.symm,coeff_zero] at hc
  exact (mem_support_iff.mp he) hc

/-- In the square setting the positive-degree part of the actual affine
filter moves; the shear is not assumed zero. This constructs two centres
(the origin and a point on a line) rather than naming a coefficient. -/
theorem square_affine_movement {r s t : ℕ}
    (hr : 0 < r) (hn : s+1 < 2*r) (hm : t < s)
    (P : MvPolynomial (Fin (s+1)) k) (hp : 0 < P.totalDegree)
    (hlarge : P.totalDegree*(s+1+(t+1)) < Fintype.card k)
    (M : Matrix (Fin (s+1)) (Fin (s+1)) (MvPolynomial (Fin r) k))
    (F : Matrix (Fin (t+1)) (Fin (t+1)) (MvPolynomial (Fin r) k))
    (hM : ∀ i j, (M i j).IsHomogeneous 1)
    (hF : ∀ i j, (F i j).IsHomogeneous 1)
    (hD : ∀ x, eval x M.det=0 ↔ x=0) (hE : ∀ x, eval x F.det=0 ↔ x=0)
    (L : Matrix (Fin (s+1)) (Fin (t+1)) k)
    (A : (Fin r → k) → Matrix (Fin (s+1)) (Fin (t+1)) k)
    (b : (Fin r → k) → (Fin (s+1) → k))
    (hA : ∀ x, x≠0 → ∀ y,
      ((eval x).mapMatrix M).mulVec ((A x).mulVec y) =
        L.mulVec (((eval x).mapMatrix F).mulVec y))
    (x₀ : Fin r → k) (hx₀ : x₀ ≠ 0)
    (covers : ∀ z : Fin (s+1) → k, ∃ x w, x≠0 ∧
      ((eval x).mapMatrix M).mulVec z = L.mulVec w) :
    ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧
      eval (b x₁ + (A x₁).mulVec y) P - eval (b x₁) P ≠
      eval (b x₂ + (A x₂).mulVec y) P - eval (b x₂) P := by
  obtain ⟨y,x₁,x₂,hx₁,hx₂,hmv⟩ := square_matrix_movement hr hp hn hm hlarge
    (homogeneousComponent P.totalDegree P)
    (homogeneousComponent_isHomogeneous _ _) (top_nonzero P hp)
    M F hM hF hD hE L A hA x₀ hx₀ covers
  have hq : P.totalDegree < Fintype.card k :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < s+1+(t+1))).trans_lt hlarge
  obtain ⟨z,hz⟩ := affine_motion_from_top P (le_refl _) hp hq
    ((A x₁).mulVec y) ((A x₂).mulVec y) (b x₁) (b x₂) hmv
  refine ⟨z • y,x₁,x₂,hx₁,hx₂,?_⟩
  simp only [Matrix.mulVec_smul]
  have he (v b : Fin (s+1) → k) : b+z • v = fun i => b i + v i*z := by
    funext i
    change b i + z * v i = b i + v i*z
    rw [mul_comm z]
  rw [he, he]
  exact hz


end SemifieldMarkers.SquareMovement
