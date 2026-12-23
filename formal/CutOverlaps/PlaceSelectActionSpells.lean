import CutOverlaps.PlaceSelectActionDerivative
import CutOverlaps.HistorySetsThreshold
import CutOverlaps.HistorySetsCost

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

variable {E : Finset (Function.End Ω)} {X : Function.End Ω → Mat}

theorem Match.readings [Fintype A] (q : Match G (letters F)) (n : ℕ) :
    ∃ X : Function.End Ω → Mat,
      (∀ i ∈ level F n, Lift (X i) i) ∧ (∀ i ∈ level F n, Short G n (X i)) ∧
        Set.InjOn X ↑(level F n) := by
  choose! X h l using (q.layers n).2
  refine ⟨X,l,fun i hi => Twist.read_layer (h i hi),?_⟩
  intro i hi j hj e
  have y := l i hi
  rw [e] at y
  exact y.action (l j hj)

theorem select_letter (i : ↥(append E a)) :
    ∃ j : ↥E, j.val * a = i.val := by
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp i.property
  exact ⟨⟨y,hy⟩,e⟩

theorem lifted_free (h : Ω.Infinite) (l : Lift M a) (m : ∀ i ∈ E, Lift (X i) i)
    (free : PlaceSelect.Free X E M) (k : ℕ) :
    Function.Injective (fun w : Fin k → ↥(append E a) =>
      (List.ofFn fun i => (w i).val).prod) := by
  choose g read using fun i : ↥(append E a) => select_letter i
  have values (w : Fin k → ↥(append E a)) :
      Lift (spells X M (g ∘ w)) (List.ofFn (fun i => (w i).val)).prod := by
    apply Lift.array
    intro i
    rw [← read (w i)]
    exact (m _ (g (w i)).property).mul l
  intro u v eq
  have p := values u
  change (List.ofFn (fun i => (u i).val)).prod = (List.ofFn (fun i => (v i).val)).prod at eq
  rw [eq] at p
  have sa := free k _ _ (p.agree (values v) h)
  funext i
  apply Subtype.ext
  rw [← read (u i),← read (v i),show g (u i) = g (v i) from congrFun sa i]

end Projective

end CutOverlaps.PlaceSelect
