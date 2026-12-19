import SemifieldMarkers.SquareMovement
namespace SemifieldMarkers.SquareMovement
open MvPolynomial Finset SemifieldMarkers.PencilDegrees
open scoped Classical
variable {k : Type*} [Field k] [Fintype k]
omit [Fintype k] in
/-- A finite evaluation discrepancy is sufficient to show that a
rational function cannot be constant in the function field. -/
theorem rational_difference_has_no_constant {r : ℕ}
    (N D : MvPolynomial (Fin r) k) {X : Type*} (c : X → Fin r → k)
    (f : X → k) (h : ∀ x, eval (c x) D ≠ 0)
    (he : ∀ x, f x = eval (c x) N / eval (c x) D)
    {x₁ x₂ : X} (hv : f x₁ ≠ f x₂) (a : k) :
    N-C a*D ≠ 0 := by
  intro hf
  have hNa := sub_eq_zero.mp hf
  have hc (x) : f x = a := by
    rw [he, hNa, map_mul, eval_C, mul_div_cancel_right₀ _ (h x)]
  exact hv ((hc x₁).trans (hc x₂).symm)

set_option maxHeartbeats 150000 in
omit [Fintype k] in
theorem affine_direction_witness {r n m : ℕ}
    (P : MvPolynomial (Fin (n+1)) k) (d : ℕ) (hd : P.totalDegree ≤ d)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k))
    (B : (Fin m → k) → Fin (n+1) → MvPolynomial (Fin r) k)
    (g : (Fin r → k) → (Fin m → k) → (Fin (n+1) → k))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1)
    (hB : ∀ y i, (B y i).totalDegree ≤ 1)
    (hD : ∀ x, x≠0 → eval x M.det≠0)
    (he : ∀ x, x≠0 → ∀ y, ((eval x).mapMatrix M).mulVec (g x y) = fun i => eval x (B y i))
    (hv : ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧
      eval (g x₁ y) P - eval (g x₁ 0) P ≠ eval (g x₂ y) P - eval (g x₂ 0) P)

    : ∃ (y : Fin m → k) (N D : MvPolynomial (Fin r) k), N.totalDegree ≤ d*(n+1) ∧
      D.totalDegree ≤ d*(n+1) ∧
      (∀ x, x≠0 → eval x D≠0) ∧
      (∀ x, x≠0 → eval (g x y) P - eval (g x 0) P = eval x N/eval x D) ∧
      (∀ a : k, N-C a*D≠0) := by
  obtain ⟨y,x₁,x₂,hx₁,hx₂,hv⟩ := hv
  let N (v : Fin m → k) := M.adjugate.mulVec (B v)
  let R (v : Fin m → k) := clearCompose P (N v) M.det d
  let Den := M.det^d
  have hR (v) : (R v).totalDegree ≤ d*(n+1) := clear_compose_degree _ _ _ _ _ hd
    (det_degree M hM) (cramer_degree M (B v) hM (hB v))
  have hDen : Den.totalDegree ≤ d*(n+1) :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (det_degree M hM))
  have hDen' (x) (hx : x≠0) : eval x Den ≠ 0 := by
    change eval x (M.det^d) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ (hD x hx)
  have hEval (x) (hx : x≠0) (v : Fin m → k) :
      eval x (R v) = eval x Den * eval (g x v) P := by
    have hVector : (fun i => eval x (N v i) / eval x M.det) = g x v := by
      funext i
      exact cramer_eval M (B v) x (g x v) (hD x hx) (he x hx v) i
    change eval x (clearCompose P (N v) M.det d) = _
    rw [clear_compose_eval P _ _ _ hd x (hD x hx),hVector]
    rw [show eval x Den = (eval x M.det)^d from map_pow (eval x) _ _]
  let X := {x : Fin r → k // x≠0}
  let f (x : X) (v : Fin m → k) := eval (g x.val v) P
  have hF (x : X) : f x y-f x 0 = eval x.val (R y-R 0)/eval x.val Den := by
    apply (eq_div_iff (hDen' _ x.property)).2
    rw [map_sub,hEval _ x.property,hEval _ x.property]
    unfold f
    ring
  have hNon := rational_difference_has_no_constant (R y-R 0) Den
    (fun x : X => x.val) (fun x => f x y-f x 0) (fun x => hDen' _ x.property)
    hF (x₁ := ⟨x₁,hx₁⟩) (x₂ := ⟨x₂,hx₂⟩) hv

  exact ⟨y,R y-R 0,Den,
    (totalDegree_sub _ _).trans (max_le (hR y) (hR 0)),hDen,
    fun x hx => hDen' x hx,
    fun x hx => hF ⟨x,hx⟩,hNon⟩

/-- The two original midpoint evaluations provide a nonconstant
rational witness of precisely the required degree budget. -/
theorem affine_bad_partners {r n m : ℕ}
    (hr : 0 < r) (P : MvPolynomial (Fin (n+1)) k) (d : ℕ) (hd : P.totalDegree ≤ d)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k))
    (B : (Fin m → k) → Fin (n+1) → MvPolynomial (Fin r) k)
    (g : (Fin r → k) → (Fin m → k) → (Fin (n+1) → k))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1)
    (hB : ∀ y i, (B y i).totalDegree ≤ 1)
    (hD : ∀ x, x≠0 → eval x M.det≠0)
    (he : ∀ x, x≠0 → ∀ y, ((eval x).mapMatrix M).mulVec (g x y) = fun i => eval x (B y i))
    (hv : ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧
      eval (g x₁ y) P - eval (g x₁ 0) P ≠ eval (g x₂ y) P - eval (g x₂ 0) P)
    (j : {x : Fin r → k // x≠0}) :
    ((univ : Finset {x : Fin r → k // x≠0}).filter (fun x =>
      ∃ a : k, ∀ y, eval (g x.val y) P - eval (g j.val y) P = a)).card ≤
      (d*(n+1))*Fintype.card k^(r-1) := by
  obtain ⟨y,N,D,hN,hD',hDet,hF,hVar⟩ := affine_direction_witness P d hd M B g hM hB hD he hv
  let X := {x : Fin r → k // x≠0}
  let f : X → (Fin m → k) → k := fun x y => eval (g x.val y) P
  let C0 := (univ : Finset X).filter (fun x => ∃ a : k, ∀ y, f x y-f j y=a)
  have hEq0 (x : X) (hx : x ∈ C0) : f x y-f x 0 = f j y-f j 0 := by
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hx).2
    calc
      _ = (f x y-f j y)-(f x 0-f j 0)+(f j y-f j 0) := by ring
      _ = _ := by rw [ha y,ha 0,sub_self,zero_add]
  have hRatio (x : X) (hx : x ∈ C0) : eval x.val N / eval x.val D = f j y-f j 0 :=
    (hF x.val x.property).symm.trans (hEq0 x hx)
  change C0.card ≤ _
  exact CorrelationTools.rational_bad_count hr (fun x : X => x.val)
    Subtype.val_injective C0 N D (f j y-f j 0) (d*(n+1))
    hN hD' (hVar _) (fun x _ => hDet x.val x.property) hRatio

end SemifieldMarkers.SquareMovement
