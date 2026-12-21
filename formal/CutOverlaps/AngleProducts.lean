import CutOverlaps.DyadicRate

/-! Composition on the ambient field, with literal words. Block
equality gives equality of functions everywhere, and hence equality
of the derivatives without a restriction on the core. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry
open Components Angles Grid

variable {A X : Type*} {b m l : ℕ}

theorem maps_agree (g : A → X → X) (n : ℕ) {x y : Path A}
    (same : block 0 n x = block 0 n y) : composeMaps g n x = composeMaps g n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have first : block 0 n x = block 0 n y := by
      funext i
      exact congrFun same ⟨i.val,by omega⟩
    have last : x n = y n := by
      simpa [block] using congrFun same ⟨n,by omega⟩
    rw [composeMaps,composeMaps,ih first,last]

theorem compose_add (g : A → X → X) (b m : ℕ) (x : Path A) :
    composeMaps g (b+m) x = composeMaps g b x ∘ composeMaps g m (shift b x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,composeMaps,ih,composeMaps]
    simp [Function.comp_assoc,shift,add_comm]

variable [Nonempty A]

def product (g : A → X → X) (u : Word A b) := composeMaps g b (extend u)

theorem read_product (g : A → X → X) (n : ℕ) (x : Path A) :
    product g (block 0 n x) = composeMaps g n x :=
  maps_agree g _ (read_extend _)

omit [Nonempty A] in
theorem shifted (n b : ℕ) (x : Path A) :
    block 0 n (shift b x) = block b n x := by
  funext i
  simp [block,shift,add_comm]

theorem join (g : A → X → X) (u : Word A b) (H : Word A m) :
    ∃ w : Word A (b+m), product g w = product g u ∘ product g H := by
  let p := place u (extend H)
  have before : block 0 b p = u := by unfold p; rw [place,before_attach,read_extend]
  have after : block 0 m (shift b p) = H := by unfold p; rw [shifted,read_place,read_extend]
  refine ⟨block 0 (b+m) p,?_⟩
  rw [read_product,compose_add,←read_product g b p,←read_product g m (shift b p),before,after]

end CutOverlaps.TestGeometry
