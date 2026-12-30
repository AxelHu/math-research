module
public import CommutingLifts.CubicTest

/-!
# A test for lifting a first jet over a finite extension of the Witt ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Polynomial Cut

variable {I K : Type*} [Field K] {e : ℕ}
variable {f : (W K)[X]} {u : (WTwo 2 K)ˣ}

abbrev Along (f : (W K)[X]) := (W K)[X] ⧸ Ideal.span {f}
abbrev along (f : (W K)[X]) : (W K)[X] →+* Along f := Ideal.Quotient.mk (Ideal.span {f})

def toSpecial (he : 0 < e) (hm : modPoly K f = X^e) : Along f →+* K :=
  Ideal.Quotient.lift (Ideal.span {f}) (special K) (by
    intro p hp
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul,special,RingHom.comp_apply,hm,map_pow]
    change (eval 0 (X : K[X]))^e * _ = 0
    rw [eval_X,zero_pow he.ne',zero_mul])

lemma lift_rep (A : Triple I (Along f)) : ∃ B, project (along f) B = A := by
  have hv : Function.Surjective (along f) := Ideal.Quotient.mk_surjective
  choose g hg using hv
  exact ⟨project g A,Prod.ext (Matrix.ext fun _ _ => hg _)
    (Prod.ext (Matrix.ext fun _ _ => hg _) (Matrix.ext fun _ _ => hg _))⟩

lemma rep_special (he : 0 < e) (hm : modPoly K f = X^e) (A : Triple I (W K)[X]) :
    project (toSpecial he hm) (project (along f) A) = project (special K) A := by
  have h (x : (W K)[X]) : toSpecial he hm (along f x) = special K x :=
    Ideal.Quotient.lift_mk _ _ _
  exact Prod.ext (Matrix.ext fun _ _ => h _)
    (Prod.ext (Matrix.ext fun _ _ => h _) (Matrix.ext fun _ _ => h _))

lemma in_kernel {A : Triple I (W K)[X]} (h : project (along f) A = 0) :
    ∃ H, A = f • H := by
  have hh (M : Matrix I I (W K)[X]) (hm : M.map (along f) = 0) : ∃ U, M = f • U := by
    have hw (i j : I) : f ∣ M i j := by
      apply Ideal.mem_span_singleton.mp
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun Z => Z i j) hm)
    choose U hu using hw
    exact ⟨Matrix.of U,Matrix.ext fun i j => hu i j⟩
  obtain ⟨X,hx⟩ := hh A.1 (congrArg Prod.fst h)
  obtain ⟨Y,hy⟩ := hh A.2.1 (congrArg (fun p => p.2.1) h)
  obtain ⟨Z,hz⟩ := hh A.2.2 (congrArg (fun p => p.2.2) h)
  exact ⟨(X,Y,Z),Prod.ext hx (Prod.ext hy hz)⟩

variable [Fintype I] [CharP K 2]

/-- A necessary condition for lifting the jet over W(k)[t]/(f).
The Witt lift B used for the test may be chosen independently. -/
theorem ramified_test (hp : ∀ a : K, IsSquare a) (he : 0 < e)
    (hf : Prime f) (hs : ¬ f ∣ derivative f) (hm : modPoly K f = X^e)
    (hu : atZero K f = 2*u.val)
    {T V E : Triple I K} {B : Triple I (WTwo 2 K)}
    (hb : IsCommuting B) (ht : project (residue 2 K) B = T)
    (hx : ErrorAt (residue 2 K) B V E)
    (hj : JetLift (toSpecial he hm) T V) :
    pair (left (T.1*T.2.1*T.2.2) V) E = 0 := by
  obtain ⟨A,W,rfl,rfl,ha,hw⟩ := hj
  obtain ⟨A,rfl⟩ := lift_rep A
  obtain ⟨V,rfl⟩ := lift_rep W
  rw [rep_special] at ht hx
  rw [rep_special,rep_special]
  have hz := equations_zero ha
  rw [proj_equations] at hz
  rw [proj_deriv] at hw
  obtain ⟨H,hH⟩ := in_kernel hz
  obtain ⟨Y,hY⟩ := in_kernel hw
  exact residual_cubic hp he hf hs hm hu hH hY hb ht hx

end Jets

end
end CommutingLifts
