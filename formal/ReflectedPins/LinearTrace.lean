import ReflectedPins.AllMarks

/-! Linear charging for all support points of cumulative limits, including one-sided support at the endpoints. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


open Shear
variable {p : ℕ} {q s t u : ℝ} {X B M : ℝ → ℝ}

theorem Trace.linear_charged (H : Trace p q X M) (hp : 0 ≤ rate p q) (hq : 0 < q) :
    Charged p q (3*q/16) X M := by
  intro ε he
  let F := Rows.Joint.linearFactor q
  have hf : 0 < F := by unfold F Rows.Joint.linearFactor;positivity
  let w := ε/F
  have hw : 0 < w := div_pos he hf
  obtain ⟨A⟩ := tuning p hw
  obtain ⟨n,E,R,hE,hi,h⟩ := H (min ε A.δ) (lt_min he A.small)
  have hh : E ≤ A.δ*n :=
    hE.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hn := (A.control R.size hh).1
  refine ⟨n,E,R,hn,?_,?_⟩
  · intro u hu
    have hz := R.all_marks A hw hh hi hp hq hu
    rwa [←mul_assoc F,show F*w=ε by rw [mul_comm];exact div_mul_cancel₀ _ hf.ne'] at hz
  · intro x hx
    have hd : min ε A.δ*n ≤ ε*n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le
    exact ⟨(h x hx).1.trans hd,(h x hx).2.trans (add_le_add le_rfl hd)⟩

theorem Trace.linear_charge (H : Trace p q X M) (hM : Counter M)
    (hX : ContinuousOn X clock) (hp : 0 ≤ rate p q) (hq : 0 < q)
    (hu : u ∈ active M) : 3*q/16*M u ≤ Z p X u :=
  (H.linear_charged hp hq).charge hM hX (by positivity) hu

theorem Trace.combined_charge (H : Trace p q X M) (hM : Counter M)
    (hX : ContinuousOn X clock) (h₁ : q ≤ p) (hp : 0 < rate p q)
    (hu : u ∈ active M) : combined p q*M u ≤ Z p X u := by
  have hq : 0 < q := by unfold rate at hp;linarith only [h₁,hp]
  unfold combined
  rcases le_total (roundedGamma p q) (3*q/16) with h|h
  · rw [max_eq_right h]
    exact H.linear_charge hM hX hp.le hq hu
  rw [max_eq_left h]
  exact H.rounded hM hX h₁ hp hu

theorem SampleTrace.linear_bound (H : SampleTrace p q s t X M)
    (hM : Counter M) (hX : ContinuousOn X clock) (T : Endpoint p q s t X B M)
    (hp : 0 ≤ rate p q) (hq : 0 < q) (ht : (p:ℝ)/2 ≤ t) :
    critical (p+1) s t (3*q/16) ≤ 0 :=
  T.bound hM ht hp (by positivity) (fun _ hu => H.trace.linear_charge hM hX hp hq hu)

end ReflectedPins
