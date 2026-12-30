module
public import CommutingLifts.Double

/-!
# The divided Hessian on the kernel and its radical
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix
variable {I R K : Type*} [CommRing R] [Field K] [Fintype I] {f : R →+* K}

/-- The residual error, with the lifted matrices left existential. -/
def ErrorAt (f : R →+* K) (A : Triple I R) (V E : Triple I K) : Prop :=
  ∃ X H, project f X = V ∧ deriv A X = (2 : R) • H ∧ project f H = E

def LiftsAt (f : R →+* K) (A : Triple I R) (V : Triple I K) : Prop :=
  ∃ X, project f X = V ∧ deriv A X = 0

variable {A : Triple I R} {V W E F : Triple I K}

lemma zero_error (h : LiftsAt f A V) : ErrorAt f A V 0 := by
  obtain ⟨X,hx,h⟩ := h
  exact ⟨X,0,hx,by rw [smul_zero,h],proj_zero _⟩

lemma ErrorAt.add (hv : ErrorAt f A V E) (hw : ErrorAt f A W F) :
    ErrorAt f A (V+W) (E+F) := by
  obtain ⟨X,H,rfl,hx,rfl⟩ := hv
  obtain ⟨Y,G,rfl,hy,rfl⟩ := hw
  exact ⟨X+Y,H+G,proj_add _ _ _,by rw [deriv_sum,hx,hy,smul_add],proj_add _ _ _⟩

lemma ErrorAt.smul (hf : Double f) (hv : ErrorAt f A V E) (b : K) :
    ErrorAt f A (b • V) (b • E) := by
  obtain ⟨X,H,rfl,hx,rfl⟩ := hv
  obtain ⟨c,rfl⟩ := hf.onto b
  exact ⟨c • X,c • H,proj_smul _ _ _,by rw [deriv_smul,hx,smul_comm],proj_smul _ _ _⟩

lemma error_exists (hf : Double f) (hv : deriv (project f A) V = 0) :
    ∃ E, ErrorAt f A V E := by
  obtain ⟨X,rfl⟩ := hf.toThickening.triple_onto V
  rw [proj_deriv] at hv
  obtain ⟨H,hh⟩ := hf.split hv
  exact ⟨_,X,H,rfl,hh,rfl⟩

variable [CharP K 2]

lemma ErrorAt.tangent (hv : ErrorAt f A V E) : deriv (project f A) V = 0 := by
  obtain ⟨X,H,rfl,hx,rfl⟩ := hv
  rw [proj_deriv,hx,proj_smul,map_ofNat,CharTwo.two_eq_zero,zero_smul]

theorem symmetry (hf : Double f) (hv : ErrorAt f A V E) (hw : ErrorAt f A W F) :
    pair W E = pair V F := by
  obtain ⟨X,H,rfl,hx,rfl⟩ := hv
  obtain ⟨Y,G,rfl,hy,rfl⟩ := hw
  rw [proj_pair,proj_pair]
  apply hf.cancel
  rw [← pair_smul,← pair_smul,← hx,← hy,trilinear,deriv_flip Y A]

theorem diagonal (hf : Double f) (hv : ErrorAt f A V E) :
    pair V E = quad (project f A) V := by
  obtain ⟨X,H,rfl,hx,rfl⟩ := hv
  rw [proj_pair,map_quad]
  apply hf.cancel
  rw [← pair_smul,← hx,hessian_self]

theorem independent (hf : Double f) (hv : ErrorAt f A V E) (hw : ErrorAt f A V F)
    (hu : deriv (project f A) W = 0) : pair W E = pair W F := by
  obtain ⟨G,hg⟩ := error_exists hf hu
  rw [symmetry hf hv hg,symmetry hf hw hg]

/-- Vanishing against the whole tangent space is necessary and sufficient
for lifting along this fixed base. -/
theorem radical (hf : Double f) (hv : ErrorAt f A V E) :
    LiftsAt f A V ↔ ∀ W, deriv (project f A) W = 0 → pair W E = 0 := by
  constructor
  · intro h W hw
    rw [independent hf hv (zero_error h) hw,pair_zero]
  intro h
  classical
  obtain ⟨Y,hy⟩ := solve_symmetric (linearPart (project f A))
    (tangent_symmetric _) E fun Z hz => by
      rw [pair_flip,h Z ((deriv_eq _ _).trans hz)]
  obtain ⟨X,H,rfl,hx,rfl⟩ := hv
  obtain ⟨B,rfl⟩ := hf.toThickening.triple_onto Y
  have hb : project f (deriv A B) = project f H := by rw [← proj_deriv,deriv_eq]; exact hy
  refine ⟨X+(2 : R) • B,?_,?_⟩
  · rw [proj_add,proj_smul,map_ofNat,CharTwo.two_eq_zero,zero_smul,add_zero]
  · rw [deriv_sum,deriv_smul,hx,← smul_add]
    suffices (2 : R) • (H+deriv A B) = (2 : R) • (0 : Triple I R) by rwa [smul_zero] at this
    rw [hf.double_project,proj_add,proj_zero,hb]
    exact Prod.ext (matrix_twice _) (Prod.ext (matrix_twice _) (matrix_twice _))

end Jets

end
end CommutingLifts
