import CutOverlaps.FreeContinuation

/-! The last fresh copy is unchanged by screening a spelling.
The screening set can constrain the entire G word at once. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Grid

variable {A : Type*} [MeasurableSpace A] {m l k : ℕ}
    {c : ℕ → ℤ} {S : Set (Path A)}

def Screening (m l : ℕ) (S : Set (Path A)) : Prop :=
  ∀ x y, block m l x = block m l y → (x ∈ S ↔ y ∈ S)

omit [MeasurableSpace A] in
theorem Screening.after (h : Screening m l S) : later m S := by
  intro x y eq
  apply h
  funext i
  apply eq
  omega

omit [MeasurableSpace A] in
theorem read_before_last (x y : Path A) :
    block m l (splice ((m+l:ℕ):ℤ) (x,y)) = block m l x := by
  funext i
  have e : (m:ℤ) + i.val < ((m+l:ℕ):ℤ) := by omega
  simp only [block,splice,e,if_true]

omit [MeasurableSpace A] in
theorem Screening.pull (h : Screening m l S) :
    splice (A := A) ((m+l:ℕ):ℤ) ⁻¹' S = S ×ˢ univ := by
  ext ⟨x,y⟩
  change splice ((m+l:ℕ):ℤ) (x,y) ∈ S ↔ x ∈ S ∧ y ∈ univ
  rw [and_iff_left (mem_univ _)]
  exact h _ _ (read_before_last x y)

theorem last_mass (p : Process A) (last : c k = ((m+l:ℕ):ℤ))
    (mS : MeasurableSet S) (screen : Screening m l S) :
    p.reference c (k+1) S = p.reference c k S := by
  rw [Process.reference,last,Measure.map_apply (measurable_splice _) mS,
    screen.pull,Measure.prod_prod,measure_univ,mul_one]

theorem last_cut (p : Process A) (last : c k = ((m+l:ℕ):ℤ))
    (mS : MeasurableSet S) (screen : Screening m l S) :
    ProbabilityTheory.cond (p.reference c (k+1)) S =
      ((ProbabilityTheory.cond (p.reference c k) S).prod p.law).map (splice ((m+l:ℕ):ℤ)) := by
  ext E mE
  rw [cond_apply mS, last_mass p last mS screen,Process.reference,last,
    Measure.map_apply (measurable_splice _) (mS.inter mE),preimage_inter,screen.pull,
    Measure.map_apply (measurable_splice _) mE,ProbabilityTheory.cond,Measure.prod_smul_left,
    Measure.restrict_prod_eq_prod_univ,Measure.smul_apply,
    Measure.restrict_apply (measurable_splice _ mE),inter_comm,smul_eq_mul]

end CutOverlaps.Angles
