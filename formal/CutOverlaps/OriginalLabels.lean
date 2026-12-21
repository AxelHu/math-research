import CutOverlaps.Realization
import Mathlib.Analysis.Analytic.Uniqueness

/-! Analytic continuation preserves equality of exact products
when a nondegenerate interval is enlarged. The partition on the
original interval is defined directly by evaluation there. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] {g : A → 𝕜 → 𝕜} {I K J : Set 𝕜}

theorem RegularSystem.analytic_words (r : RegularSystem g K J)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) K) (n : ℕ) (w : Path A) :
    AnalyticOnNhd 𝕜 (composeMaps g n w) K := by
  induction n with
  | zero => exact fun _ _ => analyticAt_id
  | succ n ih =>
    intro z hz
    exact (ih _ (r.forward (w n) (r.sub hz))).comp (smooth (w n) z hz)

theorem RegularSystem.original (r : RegularSystem g K J)
    (connected : IsPreconnected K) (inside : I ⊆ K) (live : (interior I).Nonempty)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) K) (n : ℕ) (w v : Path A) :
    multiply r.inner n w = multiply r.inner n v ↔
      EqOn (composeMaps g n w) (composeMaps g n v) I := by
  rw [r.same]
  refine ⟨fun eq => eq.mono inside,?_⟩
  intro eq
  obtain ⟨x,hx⟩ := live
  refine (r.analytic_words smooth n w).eqOn_of_preconnected_of_eventuallyEq
    (r.analytic_words smooth n v) connected (inside (interior_subset hx)) ?_
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (fun _ h => eq h)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def originalLabel (g : A → 𝕜 → 𝕜) (I : Set 𝕜) (n : ℕ) : Cells (Path A) :=
  let eval := fun w : Word A n => fun x : I => composeMaps g n (extend w) x
  Cells.byLabel (fun x => eval (block 0 n x)) (fun z => prefix_measurable (fun w => eval w = z))
    ((finite_range eval).subset (by rintro _ ⟨x,rfl⟩; exact mem_range_self _))

theorem RegularSystem.label_eq (r : RegularSystem g K J)
    (identity : ∀ n w v, multiply r.inner n w = multiply r.inner n v ↔
      EqOn (composeMaps g n w) (composeMaps g n v) I) :
    productLabel r.inner = originalLabel g I := by
  funext n
  apply Cells.ext
  intro w
  ext v
  have same (x : Path A) : multiply r.inner n (extend (block 0 n x)) = multiply r.inner n x :=
    multiply_depends _ _ (read_extend _)
  rw [product_eq,←same v,←same w,identity]
  change _ ↔ (fun x : I => composeMaps g n (extend (block 0 n v)) x) =
    fun x : I => composeMaps g n (extend (block 0 n w)) x
  exact ⟨fun eq => funext fun x => eq x.property,fun eq x hx => congrFun eq ⟨x,hx⟩⟩

end CutOverlaps.Components
