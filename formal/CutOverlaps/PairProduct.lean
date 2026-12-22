import CutOverlaps.PairSwap

/-! The finite words used by the experiment concatenate by Fin.append.
Their product is the literal composition, before restriction to a core. -/

noncomputable section
open MobiusOverlaps.Cuts Function

namespace CutOverlaps.TestGeometry
open Components

variable {A X : Type*} [Nonempty A] {a b : ℕ}

theorem product_append (f : A → X → X) (u : Word A a) (v : Word A b) :
    product f (Fin.append u v) = product f u ∘ product f v := by
  let x := MobiusOverlaps.Cuts.extend (Fin.append u v)
  have same : block 0 (a+b) x = Fin.append u v := read_extend _
  have before : block 0 a x = u := by
    funext i
    exact (congrFun same (Fin.castAdd b i)).trans (Fin.append_left _ _ i)
  have after : block 0 b (shift a x) = v := by
    rw [shifted]
    funext i
    simpa [block] using (congrFun same (Fin.natAdd a i)).trans (Fin.append_right _ _ i)
  change composeMaps f (a+b) x = _
  rw [compose_add,← read_product f a x,← read_product f b (shift a x),before,after]

theorem product_repeat (f : A → X → X) (i : A) (n : ℕ) :
    product f (fun _ : Fin n => i) = (f i)^[n] := by
  have e : (fun _ : Fin n => i) = block 0 n (fun _ => i) := rfl
  rw [e,read_product]
  clear e
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [composeMaps,ih]
    rfl

theorem product_one (f : A → X → X) (i : A) :
    product f (fun _ : Fin 1 => i) = f i := by
  rw [product_repeat,iterate_one]

end CutOverlaps.TestGeometry

namespace CutOverlaps.Line
open TestGeometry

variable {A X : Type*} [Nonempty A] {a b : ℕ} (f : A → X → X)
    (u : Word A a) (i j : A) (v : Word A b)

theorem product_false :
    product f (swapWord u i j v false) = product f u ∘ f i ∘ f j ∘ product f v := by
  simp only [swapWord, Bool.false_eq_true, ↓reduceIte, product_append, product_one]

theorem product_true :
    product f (swapWord u i j v true) = product f u ∘ f j ∘ f i ∘ product f v := by
  simp only [swapWord, ↓reduceIte, product_append, product_one]

end CutOverlaps.Line
