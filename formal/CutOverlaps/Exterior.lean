import CutOverlaps.Coordinates
import CutOverlaps.Prediction

/-! Exterior conditioning as the infimum over all finite
measurable labels of the exterior. The directed family is closed
under joins, so the ordinary chain rule passes to this infimum. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Cells

variable {A : Type*} [MeasurableSpace A]

def agreeOff (n : ℕ) (x y : Path A) := ∀ j, j < 0 ∨ (n:ℤ) ≤ j → x j = y j

def exterior (n : ℕ) (F : Cells (Path A)) : Prop :=
  ∀ x y, agreeOff n x y → y ∈ F.atPoint x

theorem exterior.pair {n : ℕ} {F G : Cells (Path A)}
    (hF : exterior n F) (hG : exterior n G) : exterior n (F.pair G) :=
  fun x y h => ⟨hF x y h,hG x y h⟩

def trivialCells (A : Type*) [MeasurableSpace A] : Cells (Path A) where
  atPoint _ := univ
  mem _ := mem_univ _
  stable := fun _ _ _ => rfl
  meas _ := MeasurableSet.univ
  finite := (finite_singleton _).subset (by rintro _ ⟨x,rfl⟩; rfl)

variable (p : Process A) (n : ℕ) (X C : Cells (Path A))

def possible :=
  {z : ℝ | ∃ F, exterior n F ∧ z = entropy p.law univ X (C.pair F)}

def outside := sInf (possible p n X C)

theorem possible_nonempty : (possible p n X C).Nonempty :=
  ⟨_,trivialCells A,fun _ _ _ => mem_univ _,rfl⟩

theorem possible_lower : ∀ z ∈ possible p n X C, 0 ≤ z := by
  rintro z ⟨F,_,rfl⟩
  exact entropy_nonneg p.law MeasurableSet.univ _ _

theorem outside_nonneg : 0 ≤ outside p n X C :=
  le_csInf (possible_nonempty p n X C) (possible_lower p n X C)

theorem outside_le {F : Cells (Path A)} (h : exterior n F) :
    outside p n X C ≤ entropy p.law univ X (C.pair F) :=
  csInf_le (show BddBelow (possible p n X C) from ⟨0,fun _ hz => possible_lower p n X C _ hz⟩)
    ⟨F,h,rfl⟩

theorem near_outside {ε : ℝ} (h : 0 < ε) :
    ∃ F, exterior n F ∧ entropy p.law univ X (C.pair F) < outside p n X C + ε := by
  obtain ⟨z,⟨F,hF,rfl⟩,hz⟩ := exists_lt_of_csInf_lt (possible_nonempty p n X C)
    (show outside p n X C < outside p n X C + ε from lt_add_of_pos_right _ h)
  exact ⟨F,hF,hz⟩

variable {X C n} {Y : Cells (Path A)}

theorem nested_cost (h : X.refines Y) (g : Y.refines C) (F : Cells (Path A)) :
    entropy p.law univ X (C.pair F) =
      entropy p.law univ Y (C.pair F) + entropy p.law univ X (Y.pair F) := by
  unfold entropy
  rw [←integral_add (score_integrable _ _ _ _).integrableOn
    (score_integrable _ _ _ _).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e : (C.atPoint x ∩ F.atPoint x) ∩ Y.atPoint x = Y.atPoint x ∩ F.atPoint x := by
    ext y
    exact ⟨fun u => ⟨u.2,u.1.2⟩,fun u => ⟨⟨g x u.1,u.2⟩,u.1⟩⟩
  have d : (C.atPoint x ∩ F.atPoint x) ∩ X.atPoint x =
      (Y.atPoint x ∩ F.atPoint x) ∩ X.atPoint x := by
    ext y
    exact ⟨fun u => ⟨⟨h x u.2,u.1.2⟩,u.2⟩,fun u => ⟨⟨g x u.1.1,u.1.2⟩,u.2⟩⟩
  simp only [score,pointCost,pair,e,d]
  ring

theorem outside_chain (n : ℕ) (h : X.refines Y) (g : Y.refines C) :
    outside p n X C = outside p n Y C + outside p n X Y := by
  apply le_antisymm
  · by_contra! bad
    let δ := (outside p n X C - (outside p n Y C + outside p n X Y)) / 2
    have hd : 0 < δ := half_pos (sub_pos.mpr bad)
    obtain ⟨F,f,a⟩ := near_outside p n Y C hd
    obtain ⟨G,j,b⟩ := near_outside p n X Y hd
    have u := outside_le p n X C (f.pair j)
    rw [nested_cost p h g] at u
    have d : (C.pair (F.pair G)).refines (C.pair F) :=
      fun _ _ v => ⟨v.1,v.2.1⟩
    have e : (Y.pair (F.pair G)).refines (Y.pair G) :=
      fun _ _ v => ⟨v.1,v.2.2⟩
    have w := u.trans (add_le_add (entropy_mono p.law MeasurableSet.univ Y d)
      (entropy_mono p.law MeasurableSet.univ X e))
    unfold δ at a b
    linarith only [a,b,w]
  · refine le_csInf (possible_nonempty p n X C) ?_
    rintro z ⟨F,f,rfl⟩
    rw [nested_cost p h g]
    exact add_le_add (outside_le p n Y C f) (outside_le p n X Y f)

end CutOverlaps.Cells
