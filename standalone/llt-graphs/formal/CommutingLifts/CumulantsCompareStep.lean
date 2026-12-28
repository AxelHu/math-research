module
public import CommutingLifts.CumulantsNatural
public import CommutingLifts.CumulantsSliceMap
public import CommutingLifts.CumulantsHyperplane

/-!
# Comparison before substitution, with the full image as witness
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate Stock MvPolynomial Cochains
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s t : ℕ} {D : g.Setting s} {B : g.Setting t}
    (A : Stock V L) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

variable {π σ : Part s} {π' σ' : Part t}

omit [Fintype T] in
theorem same_whole (h : Setoid.comap D.c π = Setoid.comap B.c π') :
    D.whole A K π = B.whole A K π' := by
  unfold whole
  rw [h]

theorem same_choice (h : Setoid.comap D.c π = Setoid.comap B.c π')
    {M : Type*} [LinearOrder M] [Fintype M] {U : Stock V M}
    {P : Matrix U.Word A.Word K} (hP : A.Natural U P) :
    D.matrix hP π = B.matrix hP π' := by
  apply D.cancel U π
  rw [D.formula,same_whole U h,same_whole A h,B.formula]

abbrev offset (c : T → Clr s) (b : Pairs T → ℕ) (π σ : Part s) (K : Type*) [CommRing K] :
    MvPolynomial T K :=
  ∏ e : Pairs T, (X e.val.1 - X e.val.2) ^
    (if Split π σ (c e.val.1) (c e.val.2) then b e else 0)

omit [Fintype V] [Fintype C] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem same_offset {b : Pairs T → ℕ} {c : T → Clr s} {c' : T → Clr t}
    (hπ : Setoid.comap c π = Setoid.comap c' π')
    (hσ : Setoid.comap c σ = Setoid.comap c' σ') :
    offset c b π σ K = offset c' b π' σ' K := by
  apply Finset.prod_congr rfl
  intro e _
  have he : Split π σ (c e.val.1) (c e.val.2) ↔
      Split π' σ' (c' e.val.1) (c' e.val.2) := by
    change (Setoid.comap c π _ _ ∧ ¬ Setoid.comap c σ _ _) ↔ _
    rw [hπ,hσ]
    exact Iff.rfl
  rw [if_congr he rfl rfl]

/-- Compare normalized matrices in the separate diagram variables.
The coefficients can safely be identified only after this step. -/
theorem compare_step (hπ : Setoid.comap D.c π = Setoid.comap B.c π')
    (hσ : Setoid.comap D.c σ = Setoid.comap B.c σ')
    (h : σ ≤ π) (k : σ' ≤ π') {a b : MvPolynomial T K}
    (hr : offset D.c D.b π σ K * a = offset B.c B.b π' σ' K * b) :
    b • (D.R A K).display.step π σ h = a • (B.R A K).display.step π' σ' k := by
  have eq := D.transition (K := K) A π σ h
  rw [same_whole A hπ,B.transition A π' σ' k,same_whole A hσ] at eq
  have he := congrArg (fun M => b • M) eq
  change b • ((B.R A K).display.P π' σ' • _) =
    b • ((D.R A K).display.P π σ • _) at he
  change (D.R A K).display.P π σ * a = (B.R A K).display.P π' σ' * b at hr
  rw [smul_smul,mul_comm b,← hr,mul_smul,smul_comm b] at he
  apply B.cancel A σ'
  rw [Matrix.mul_smul,Matrix.mul_smul]
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ ((D.R A K).display.nonvanish π σ h)
    (congrFun (congrFun he.symm i) j)

theorem same_step (hπ : Setoid.comap D.c π = Setoid.comap B.c π')
    (hσ : Setoid.comap D.c σ = Setoid.comap B.c σ')
    (h : σ ≤ π) (k : σ' ≤ π') (hb : B.b = D.b) :
    (D.R A K).display.step π σ h = (B.R A K).display.step π' σ' k := by
  have hr : offset D.c D.b π σ K * 1 = offset B.c B.b π' σ' K * 1 := by
    rw [hb,same_offset hπ hσ]
  simpa only [one_smul] using compare_step A hπ hσ h k hr

end Grid.Setting

end Cumulants

end
end CommutingLifts
