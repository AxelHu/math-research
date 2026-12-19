import MovingExceptions.ThreeChart

/-! Evaluate the displayed chart in the full coefficient basis.
The fibre variable is allowed to vary with the coefficients. -/
noncomputable section
namespace MovingExceptions.ThreeRows
open Module Set MeasureTheory MovingExceptions.Quadratics
open scoped ENNReal

abbrev Y := (Fin 8 → ℝ) × ℝ

def project (p : Chart) (x : X) : Y :=
  (fun i => x (.inl i),x (.inr 0) + p.2.2.2 * x (.inr 1))

def liftPoint (y : Y) : X := Sum.elim y.1 ![y.2,0]

theorem side_value (p : Chart) (x : X) (a : A) :
    letter (liftPoint (project p x)) (base a) = letter x (base a) := by
  cases a <;> rfl

theorem factors (p : Chart) (x : X) :
    observe (encode p) x = observe (encode p) (liftPoint (project p x)) := by
  funext i
  unfold observe
  simp only [Term,Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a _
    induction a using Sym2.inductionOn with
    | _ b c =>
      simp only [term,word,Sym2.map_mk,mon_pair,side_value]
  apply congrArg₂ (· + ·)
  · rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Fin.sum_univ_two,term,word,mon_pair,side_value]
    simp [encode,side,letter,liftPoint,project]
    ring
  · simp only [Fin.sum_univ_three,term,word,encode]
    simp [mon_pair,side,letter,liftPoint,project]
    ring

theorem reduced_smooth (r : Rows) : ContDiff ℝ 1 (fun y => observe r (liftPoint y)) := by
  have hl : ContDiff ℝ 1 liftPoint := by
    apply contDiff_pi.mpr
    rintro (i|j)
    · simp only [liftPoint,Sum.elim_inl]
      fun_prop
    · fin_cases j <;> simp [liftPoint] <;> fun_prop
  refine contDiff_pi.mpr fun i => ?_
  unfold observe
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul ((smooth j).comp hl)

theorem family_null {K : Fin 8 → Set ℝ} (S : Set X)
    (hk : ∀ x ∈ S, ∀ i, x (.inl i) ∈ K i)
    (hd : dimH (Set.pi Set.univ K ×ˢ (Set.univ : Set ℝ)) < 3)
    (p : Chart) : volume (observe (encode p) '' S) = 0 := by
  have hz := Fixed.vector_null _ (reduced_smooth (encode p))
    (show dimH (Set.pi Set.univ K ×ˢ (Set.univ : Set ℝ)) < ↑(3:ℕ) by simpa)
  apply measure_mono_null _ hz
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨project p x,⟨fun i _ => hk x hx i,mem_univ _⟩,(factors p x).symm⟩

end MovingExceptions.ThreeRows
