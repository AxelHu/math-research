module
public import CommutingLifts.PrismArcsCell

/-!
# Subquotients for the five defects, with explicit membership tests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

variable (S : Type*) [CommRing S] [Algebra S R]

def T : Cell S R :=
  ⟨multiples S p.x ⊓ multiples S p.y, multiples S p.u ⊔ multiples S p.v⟩

def L : Cell S R :=
  ⟨multiples S p.u ⊓ multiples S p.v, multiples S p.w⟩

def D : Cell S R :=
  ⟨killed S p.w, killed S p.u ⊔ killed S p.v⟩

def K : Cell S R :=
  ⟨killed S p.u ⊓ killed S p.v,
   (killed S p.x ⊔ killed S p.y) ⊔
   (scaled S (p.y - p.d) p.u ⊔ scaled S (p.x + p.d) p.v)⟩

def W : Cell S R :=
  ⟨killed S p.x ⊓ killed S p.y,
   scaled S (p.x + p.A) p.y ⊔ scaled S (p.y + p.B) p.x⟩

theorem T_hi (z) :
    z ∈ (p.T S).hi ↔ (∃ g, p.x * g = z) ∧ ∃ h, p.y * h = z := Iff.rfl
theorem T_lo (z) :
    z ∈ (p.T S).lo ↔ ∃ g h, p.u * g + p.v * h = z := mem_both S _ _ z

theorem L_hi (z) :
    z ∈ (p.L S).hi ↔ (∃ g, p.u * g = z) ∧ ∃ h, p.v * h = z := Iff.rfl
theorem L_lo (z) :
    z ∈ (p.L S).lo ↔ ∃ g, p.w * g = z := Iff.rfl

theorem D_hi (z) : z ∈ (p.D S).hi ↔ p.w * z = 0 := Iff.rfl
theorem D_lo (z) : z ∈ (p.D S).lo ↔ ∃ g h, p.u * g = 0 ∧ p.v * h = 0 ∧ g + h = z := by
  change z ∈ killed S p.u ⊔ killed S p.v ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨g,hg,h,hh,e⟩
    exact ⟨g,h,hg,hh,e⟩
  · rintro ⟨g,h,hg,hh,e⟩
    exact ⟨g,hg,h,hh,e⟩

theorem K_hi (z) : z ∈ (p.K S).hi ↔ p.u * z = 0 ∧ p.v * z = 0 := Iff.rfl

theorem K_lo (z) : z ∈ (p.K S).lo ↔
    ∃ i j g h, p.x * i = 0 ∧ p.y * j = 0 ∧ p.u * g = 0 ∧ p.v * h = 0 ∧
      i + j + ((p.y - p.d) * g + (p.x + p.d) * h) = z := by
  simp only [K, Submodule.mem_sup, mem_scaled, mem_killed]
  constructor
  · rintro ⟨_,⟨i,hi,j,hj,rfl⟩,_,⟨_,⟨g,hg,rfl⟩,_,⟨h,hh,rfl⟩,rfl⟩,e⟩
    exact ⟨i,j,g,h,hi,hj,hg,hh,e⟩
  · rintro ⟨i,j,g,h,hi,hj,hg,hh,rfl⟩
    exact ⟨_,⟨i,hi,j,hj,rfl⟩,_,⟨_,⟨g,hg,rfl⟩,_,⟨h,hh,rfl⟩,rfl⟩,rfl⟩

theorem W_hi (z) : z ∈ (p.W S).hi ↔ p.x * z = 0 ∧ p.y * z = 0 := Iff.rfl

theorem W_lo (z) : z ∈ (p.W S).lo ↔
    ∃ i j, p.y * i = 0 ∧ p.x * j = 0 ∧ (p.x + p.A) * i + (p.y + p.B) * j = z := by
  simp only [W, Submodule.mem_sup, mem_scaled]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,e⟩
    exact ⟨i,j,hi,hj,e⟩
  · rintro ⟨i,j,hi,hj,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩

def includeStep : R →ₗ[S] p.Step where
  toFun := p.inc
  map_add' := map_add p.inc
  map_smul' := by intros; ext <;> simp

theorem includeStep_apply (z) : p.includeStep S z = p.inc z := rfl

theorem killRight {z : R} (h : p.y * z = 0) : p.u * z = 0 := by
  linear_combination z * p.yu - p.V * h

theorem killLeft {z : R} (h : p.x * z = 0) : p.v * z = 0 := by
  linear_combination z * p.xv - p.U * h

theorem uvV : p.V * p.v = -p.w := by
  have h := p.other_w
  have he := p.yb
  unfold V
  unfold d at he
  linear_combination h + he

theorem uvU : p.U * p.u = p.w := by
  have h := p.xa
  unfold U w
  unfold d at h
  linear_combination h

end Board

end PrismArcs

end
end CommutingLifts
