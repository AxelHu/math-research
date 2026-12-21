import CutOverlaps.AnchorScale
import CutOverlaps.AmplitudeBound

/-! A report cell need only be accurate on the inner domain.
The separating pair may be any two distinct points of the core. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry
open Components Geometric Phase

variable {𝕜 A : Type*} [RCLike 𝕜] [Nonempty A] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    [CompactSpace I] {x y : 𝕜} {b N m a k : ℕ} {u w : Path A} {P : Cells (Path A)}
    {d : Distortion.Data g Z} {ε : ℝ}

theorem read_close (acc : Accurate r.inner b P ε) (hu : u ∈ P.atPoint w)
    (hx : x ∈ I) :
    dist (product g (block 0 b u) x) (product g (block 0 b w) x) ≤ ε := by
  have q := (Action.at_le (multiply r.inner b u)
    (multiply r.inner b w) ⟨x,hx⟩).trans (acc u w hu)
  rw [Subtype.dist_eq,←eval_block r,←eval_block r] at q
  exact q

theorem report_scale (sub : Z ⊆ I) (hx : x ∈ Z) (hy : y ∈ Z) (apart : y ≠ x)
    (cost : d.C^(b+m) ≤ (2:ℝ)^k) (small : 2*period k ≤ dist y x)
    (acc : Accurate r.inner b P (period (2*k))) (hu : u ∈ P.atPoint w) (H : Word A m) :
    ∀ z ∈ Z, Comparable (outerCost d)
      (anchor g (block 0 b w) H x * ‖deriv (product g (block 0 b u) ∘ product g H) z‖) 1 := by
  intro z hz
  exact outer_scale d H hx hz (compare_at d _ _ hx hy apart
    (read_close acc hu (sub hx)) (read_close acc hu (sub hy))
    ((pow_le_pow_right₀ d.big (Nat.le_add_right b m)).trans cost) small)

variable [CompactSpace J]

omit [MeasurableSpace A] in
theorem reverse_relevant (pos : 0 < a) (u v : Path A)
    (perm : permitted a N (difference r.outer b u v) (difference r.inner b u v)) :
    Relevant r (a+3) N (block 0 b v) (block 0 b u) := by
  rw [Relevant,pairHeight,norm_read,norm_read,difference,difference,
    dist_comm (multiply r.inner b v),dist_comm (multiply r.outer b v)]
  exact ⟨perm.1,perm.2.resolve_left pos.ne'⟩

end CutOverlaps.TestGeometry
