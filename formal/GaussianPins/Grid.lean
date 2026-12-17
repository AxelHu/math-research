import GaussianPins.Mask
import GaussianPins.Reading

/-!
# The square grid of Gaussian digits

The two integer coordinates are stored separately, then enumerated
by a single finite type for the reading argument.
-/
noncomputable section
open Complex Metric MeasureTheory Set
namespace GaussianPins

abbrev Index (m : ℕ) := Fin ((2*m+1)*(2*m+1))
def pair (m : ℕ) : Index m ≃ Fin (2*m+1) × Fin (2*m+1) := finProdFinEquiv.symm
def coord {m : ℕ} (a : Fin (2*m+1)) : ℤ := (a.val:ℤ) - m
def grid (m : ℕ) (a : Index m) : ℂ :=
  ⟨(coord (pair m a).1 : ℝ), (coord (pair m a).2 : ℝ)⟩

lemma grid_lattice (m : ℕ) (a : Index m) : lattice (grid m a) :=
  ⟨_,_,rfl,rfl⟩

lemma coord_bound {m : ℕ} (a : Fin (2*m+1)) : |(coord a : ℝ)| ≤ m := by
  have h : |coord a| ≤ (m:ℤ) := by
    rw [abs_le]
    unfold coord
    have := a.isLt
    omega
  exact_mod_cast h

lemma grid_bound (m : ℕ) (a : Index m) : ‖grid m a‖ ≤ 2*(m:ℝ) := by
  rw [two_mul]
  exact (norm_le_abs_re_add_abs_im _).trans
    (add_le_add (coord_bound (pair m a).1) (coord_bound (pair m a).2))

lemma coord_separated {m : ℕ} {x y : Fin (2*m+1)} (hne : x ≠ y) :
    1 ≤ |(coord x : ℝ) - coord y| := by
  have h : (1 : ℤ) ≤ |coord x - coord y| := by
    rw [le_abs]
    unfold coord
    have hxy : x.val ≠ y.val := fun e => hne (Fin.ext e)
    omega
  exact_mod_cast h

lemma grid_gap (m : ℕ) (a b : Index m) (hne : a ≠ b) : 1 ≤ dist (grid m a) (grid m b) := by
  rw [Complex.dist_eq]
  by_cases h : (pair m a).1 = (pair m b).1
  · have h' : (pair m a).2 ≠ (pair m b).2 :=
      fun h₂ => hne ((pair m).injective (Prod.ext h h₂))
    exact (coord_separated h').trans (abs_im_le_norm (grid m a - grid m b))
  · exact (coord_separated h).trans (abs_re_le_norm (grid m a - grid m b))

lemma grid_surj {m : ℕ} {a b : ℤ} (ha : |a| ≤ (m:ℤ)) (hb : |b| ≤ (m:ℤ)) :
    ∃ j : Index m, grid m j = ⟨a,b⟩ := by
  rw [abs_le] at ha hb
  let x : Fin (2*m+1) := ⟨(a+m).toNat,by omega⟩
  let y : Fin (2*m+1) := ⟨(b+m).toNat,by omega⟩
  have hx : coord x = a := by unfold coord x; dsimp; omega
  have hy : coord y = b := by unfold coord y; dsimp; omega
  exact ⟨(pair m).symm (x,y),by simp [grid,hx,hy]⟩

/-- For use with an arbitrary compact self-similar image, independent
of the coding conventions in this development. -/
def PlanarFailure : Prop :=
  ∃ (A : Set ℂ) (r : ℝ) (u : Circle) (d : Fin 169 → ℂ) (G : Set Circle),
    IsCompact A ∧ A.Nonempty ∧ 1 < dimH A ∧
    0 < r ∧ r < 1 ∧ DenseRange (fun k : ℕ => u^k) ∧
    A = ⋃ i, (fun z => d i + (r:ℂ)*(u:ℂ)*z) '' A ∧
    (∀ i j, i ≠ j → Disjoint ((fun z => d i + (r:ℂ)*(u:ℂ)*z) '' A)
      ((fun z => d j + (r:ℂ)*(u:ℂ)*z) '' A)) ∧
    IsGδ G ∧ Dense G ∧ ∀ v ∈ G, volume (project v '' A) = 0

end GaussianPins
