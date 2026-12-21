import CutOverlaps.CrossingSplit

/-! At a deterministic letter position use a label with at most
7^d values, regardless of the physical depth. Prefix and label
recover the original cell on a crossing event. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (j : Fin m)
variable (θ : K → Fin 3)


def color (z : K → ℤ) : K → Fin 7 := fun l => ⟨(z l % 7).toNat,by omega⟩

omit [Fintype K] in
theorem color_unique {u v : K → ℤ} (eq : color u = color v)
    (lo : ∀ l, u l ≤ v l + 4) (hi : ∀ l, v l ≤ u l + 4) : u = v := by
  funext l
  have c' : (u l % 7).toNat = (v l % 7).toNat := congrArg Fin.val (congrFun eq l)
  have b := lo l
  have d := hi l
  omega

variable (i d : ℕ)

def badge (x : Samples q) :=
  color (a.tag s c q θ j x (a.rowLevel s c q j i x - d))

def cutCells := (rowPrefix q j i).pair (label (a.badge s c q j θ i d))

theorem badge_known (norm : normalized s c) (hi : i ≤ a.len j) {x y : Samples q}
    (hy : y ∈ (rowPrefix q j i).atPoint x) {u : ℕ}
    (align : a.rowLevel s c q j i x = u+d) :
    a.badge s c q j θ i d y = a.badge s c q j θ i d x ↔
      a.tag s c q θ j y u = a.tag s c q θ j x u := by
  have ey : a.rowLevel s c q j i y = a.rowLevel s c q j i x :=
    congrArg RatioMark.level (prefix_level hy)
  rw [badge,badge,ey,align,Nat.add_sub_cancel]
  refine ⟨fun e => color_unique e ?_ ?_,congrArg _⟩
  · intro l
    rw [tag,tag,shift_label,shift_label]
    apply Natural.neighbor (w := 4)
    rw [dist_sub_right]
    exact a.prefix_diameter s c q j i norm hi hy (show u ≤ _ by omega)
  intro l
  rw [tag,tag,shift_label,shift_label]
  apply Natural.neighbor (w := 4)
  rw [dist_sub_right,dist_comm]
  exact a.prefix_diameter s c q j i norm hi hy (show u ≤ _ by omega)

variable [Nonempty A] (h : ℕ) (x : Samples q)

theorem cut_exact (norm : normalized s c)
    (pos : a.crossing s c q j h x = i)
    (align : a.rowLevel s c q j i x = a.localTime s c q j h x+d) :
    ((a.crossingRow s c q j θ).cells h).atPoint x = (a.cutCells s c q j θ i d).atPoint x := by
  ext y
  rw [crossingRow,a.screened_at,pos]
  have hi := (pos ▸ a.crossing_le s c q j h x : i ≤ a.len j)
  exact ⟨fun e => ⟨e.1,(a.badge_known s c q j θ i d norm hi e.1 align).mpr e.2⟩,
    fun e => ⟨e.1,(a.badge_known s c q j θ i d norm hi e.1 align).mp e.2⟩⟩

end CutOverlaps.Dictionary.Layout
