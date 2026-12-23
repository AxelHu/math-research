import CutOverlaps.PlaceSelectInduct

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {S : Subring ℂ} {X Y : Mat} {G : Finset Mat}

def Contains (S : Subring ℂ) (X : Mat) : Prop :=
  ∀ i j, X i j ∈ S

theorem Contains.mul (x : Contains S X) (y : Contains S Y) : Contains S (X*Y) := by
  intro i j
  rw [mul_entry]
  exact S.add_mem (S.mul_mem (x _ _) (y _ _)) (S.mul_mem (x _ _) (y _ _))

theorem Contains.inv (x : Contains S X) (u : Signed X) : Contains S X⁻¹ := by
  have pd : X.det⁻¹ ∈ S := by
    rcases u with h|h <;> rw [h] <;> simp
  have tr : X.trace ∈ S := by
    rw [trace_fin_two]
    exact S.add_mem (x _ _) (x _ _)
  intro i j
  rw [inverse_linear,smul_apply,smul_eq_mul,sub_apply,smul_apply,smul_eq_mul]
  apply S.mul_mem pd
  exact S.sub_mem (S.mul_mem tr (by simp [Matrix.one_apply]; split <;> simp)) (x i j)

theorem Contains.word (s : ∀ Y ∈ G, Contains S Y) (h : X ∈ words G) : Contains S X := by
  induction h using Submonoid.closure_induction with
  | mem Y hy => exact s Y hy
  | one =>
    intro i j
    rw [Matrix.one_apply]
    split <;> simp
  | mul _ _ _ _ x y => exact x.mul y

/-- Free products at polynomial weight cost for signed two by two
matrices. Only injectivity of the original lifts is required. The
retained products are distinct even modulo a sign. -/
theorem select (D : Finset Mat) (u : ∀ Y ∈ D, Signed Y) (f : DensePair D)
    (S : Subring ℂ) (narrow : Places.Narrow ↑S) (all : ∀ Y ∈ D, ∀ i j, Y i j ∈ S) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ H : Finset Mat, (∀ h ∈ H, h ∈ words D) ∧
      ∀ {ι : Type} (n : ℕ) (X : ι → Mat) (U : Finset ι) (w : ι → ℝ),
        (∀ i ∈ U, Short D n (X i)) → Set.InjOn X ↑U → (∀ i ∈ U, 0 ≤ w i) →
        ∃ E ⊆ U, ∃ h ∈ H,
          c * (∑ i ∈ U, w i) ≤ ((n:ℝ)+1)^k * (∑ i ∈ E, w i) ∧
          Free X E h ∧ (2 ≤ E.card → ∃ i j : ↥E, Independent (X i*h) (X j*h)) := by
  obtain ⟨k,H,hh,run⟩ := start u f narrow
  refine ⟨k,((2:ℝ)^k)⁻¹,by positivity,H,hh,?_⟩
  intro ι n X U w len inj pos
  let r : Sample D := ⟨ι,n,X,U,w,len,inj,pos⟩
  obtain ⟨E,sub,h,hH,cost,free,sep⟩ := run r (fun _ hx _ hy =>
    ((Contains.word all hy).inv (Signed.word u hy)).mul (Contains.word all hx))
  refine ⟨E,sub,h,hH,?_,free,sep⟩
  rw [inv_mul_le_iff₀ (by positivity),← mul_assoc,← mul_pow]
  exact cost

end CutOverlaps.PlaceSelect
