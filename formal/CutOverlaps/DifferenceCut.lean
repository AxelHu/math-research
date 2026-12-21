import CutOverlaps.DifferenceAnalytic

/-! Exact factorization of the contrast, in the order used by
the stationarity and continuation arguments. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components TestGeometry

variable {A : Type*} {g : A → ℂ → ℂ} {I J : Set ℂ}
    {m n : ℕ} {x y : Path A}

theorem factor (g : A → ℂ → ℂ) (le : m ≤ n)
    (same : block (n-m) m y = block (n-m) m x) (w : I) :
    difference g n x y w = difference g (n-m) x y (pull g m (shift (n-m:ℕ) x) w) := by
  have eq := maps_agree g m (show block 0 m (shift (n-m:ℕ) y) = block 0 m (shift (n-m:ℕ) x) by
    rw [shifted,shifted,same])
  have cut (v : Path A) :
      composeMaps g n v = composeMaps g (n-m) v ∘ composeMaps g m (shift (n-m:ℕ) v) :=
    (congrArg (fun k => composeMaps g k v) (Nat.sub_add_cancel le).symm).trans
      (compose_add g (n-m) m v)
  rw [difference,cut y,cut x,eq]
  rfl

theorem offset [Nonempty A] (g : A → ℂ → ℂ) (n : ℕ) (x y : Path A) (H : Word A m) (w : ℂ) :
    Guarded.offset g n x y H w = difference g n x y (product g H w) := by
  change product g (block 0 n y) (product g H w) - product g (block 0 n x) (product g H w) = _
  rw [read_product,read_product]
  rfl

variable [CompactSpace I]

theorem read (r : RegularSystem g I J) (n : ℕ) (x y : Path A) (w : I) :
    ‖difference g n x y w‖ ≤ dist (multiply r.inner n y) (multiply r.inner n x) := by
  rw [difference,←dist_eq_norm,←r.value n y w,←r.value n x w]
  exact Action.at_le (multiply r.inner n y) (multiply r.inner n x) w

end CutOverlaps.Interpolate
