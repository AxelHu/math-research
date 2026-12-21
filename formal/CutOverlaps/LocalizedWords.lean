import CutOverlaps.PooledDiscs
import CutOverlaps.DiscSample
import CutOverlaps.LogSlope

/-! Transfer off-disk point estimates to all points of the enlarged
domain after composition. Nonvanishing follows from the modulus bound. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Avoid

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {B q C T N b m : ℕ} {L : ℝ}

theorem inside_core (r : RegularSystem g I J) (hm : 0 < m) (w : Path A) :
    MapsTo (composeMaps g m w) J I := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [compose_first]
  exact (r.forward _).comp (r.stays _ _)

variable [Nonempty A] [CompactSpace I] [CompactSpace J]

def Localized (r : RegularSystem g I J) (B N b : ℕ) (L : ℝ) (H : Word A m) : Prop :=
  ∀ u v : Word A b, Relevant r B N u v →
    ∀ z ∈ J,
      let F := contrast g u v ∘ composeMaps g m (extend H)
      F z ≠ 0 ∧ ‖deriv F z / F z‖ ≤ 1 ∧
        normGap r.inner u v * tolerance (L*N*pairHeight r u v) ≤ ‖F z‖

theorem PointEstimate.comp {u v : Word A b} (rel : Relevant r B N u v) (hn : 0 < N)
    (w : Path A) {z : 𝕜} (hz : z ∈ J)
    (off : PointEstimate r C T N L u v (composeMaps g m w z))
    (decay : ‖deriv (composeMaps g m w) z‖ ≤ tolerance (((T+B+C)*N:ℕ):ℝ)) :
    let F := contrast g u v ∘ composeMaps g m w
    F z ≠ 0 ∧ ‖deriv F z / F z‖ ≤ 1 ∧
      normGap r.inner u v * tolerance (L*N*pairHeight r u v) ≤ ‖F z‖ := by
  exact ⟨norm_pos_iff.mp ((mul_pos rel.1 (tolerance_pos _)).trans_le off.1),
    chain_slope hn rel.2 (contrast_diff r u v (r.stays m w hz)) (r.word_diff m w hz)
      off.2 decay,off.1⟩

theorem DiscEstimates.pull (h : DiscEstimates r B q C T N b L)
    (hn : 0 < N) (hm : 0 < m)
    (decay : ∀ w : Path A, ∀ z ∈ J,
      ‖deriv (composeMaps g m w) z‖ ≤ tolerance (((T+B+C)*N:ℕ):ℝ)) :
    ∃ centers : Discs A b q B N → 𝕜, ∀ H : Word A m,
      H ∈ Avoid.safe r.outer Subtype.val m (tolerance ((C*N:ℕ):ℝ)) centers →
        Localized r B N b L H := by
  obtain ⟨centers,all⟩ := h.pool
  refine ⟨centers,?_⟩
  intro H safe u v rel z hz
  have far := (r.safe_iff (m := m) centers (tolerance ((C*N:ℕ):ℝ)) (extend H)).mp
    (by rwa [read_extend])
  exact PointEstimate.comp rel hn (extend H) hz
    (all _ (inside_core r hm (extend H) hz) (fun i => far i z hz) u v rel)
    (decay _ _ hz)

end CutOverlaps.Geometric
