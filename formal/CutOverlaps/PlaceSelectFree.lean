import CutOverlaps.PlaceSelectHit
import CutOverlaps.PlaceSelectConnector

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {ι : Type} {X : ι → Mat} {U : Finset ι} {h : Mat} {i j : ι}

def spells (X : ι → Mat) {U : Finset ι} (h : Mat) {k : ℕ} (w : Fin k → ↥U) : Mat :=
  (List.ofFn (fun i => X (w i)*h)).prod

def Free (X : ι → Mat) (U : Finset ι) (h : Mat) : Prop :=
  ∀ k, ∀ a b : Fin k → ↥U, Same (spells X h a) (spells X h b) → a = b

def First (X : ι → Mat) (U : Finset ι) (h : Mat) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, Hit X U h i j → i = j

theorem spells_cons {k : ℕ} (u : Fin (k+1) → ↥U) :
    spells X h u = X (u 0) * h * spells X h (fun i : Fin k => u i.succ) := by
  unfold spells
  rw [List.ofFn_succ,List.prod_cons]

theorem tail_mem (hi : i ∈ U) : X i * h ∈ tails X U h :=
  Submonoid.subset_closure ⟨i,hi,rfl⟩

theorem spells_mem {k : ℕ} (u : Fin k → ↥U) : spells X h u ∈ tails X U h := by
  induction k with
  | zero => simp [spells]
  | succ k ih => rw [spells_cons]; exact mul_mem (tail_mem (u 0).property) (ih _)

theorem First.free (d : First X U h) (ok : ∀ t ∈ U, Signed (X t)) (s : Signed h) :
    Free X U h := by
  intro k u w
  induction k with
  | zero => exact fun _ => Subsingleton.elim _ _
  | succ k ih =>
    intro eq
    rw [spells_cons,spells_cons] at eq
    have e : u 0 = w 0 := Subtype.ext (d _ (u 0).property _ (w 0).property
      ⟨_,spells_mem _,_,spells_mem _,eq⟩)
    rw [e] at eq
    have p := ih _ _ (eq.cancel ((ok _ (w 0).property).mul s).ne)
    funext t
    exact Fin.cases e (fun i => congrFun p i) t

theorem Hit.symm (e : Hit X U h i j) : Hit X U h j i := by
  obtain ⟨A,ha,B,hb,t⟩ := e
  refine ⟨B,hb,A,ha,?_⟩
  rcases t with t|t
  · exact .inl t.symm
  exact .inr (by rw [t]; ext x y; simp)

theorem Hit.refl (X : ι → Mat) (U : Finset ι) (h : Mat) (i : ι) :
    Hit X U h i i := ⟨1,one_mem _,1,one_mem _,.inl rfl⟩

end CutOverlaps.PlaceSelect
