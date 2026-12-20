import HolomorphicOverlaps.PlaneCloud

/-!
# One approximate zero at every arrival, followed by free propagation
-/

noncomputable section
namespace HolomorphicOverlaps.Arena
open Set Filter Topology

variable {S I κ : Type*} {b : κ → κ} {F : κ → PartialEquiv I I}
  {A : Layout κ} {p : ℂ} {e η τ c r s : ℝ} {n : ℕ}
  {g : Arena S I κ b F} {G f : S → ℂ → ℂ} {i j k : S}

def Quiet (g : Arena S I κ b F) (A : Layout κ) (f : S → ℂ → ℂ) (τ : ℝ)
    (i : S) (x : ℂ) : Prop := x ∈ g.zone A i ∧ ‖f i x‖ ≤ 2 * τ

namespace Tracks

lemma seed (h : g.Tracks A G f e η τ c) (ha : A.Room p r e) (n : ℕ) (i : S) :
    ∃ x ∈ g.zone A i, ‖f i x‖ ≤ (1/4)^n * η + (3/2)*τ := by
  induction n generalizing i with
  | zero =>
    have hx := (ha.smaller h.radius.le).center le_rfl (g.label i)
    refine ⟨_, hx, ?_⟩
    rw [pow_zero, one_mul]
    exact (h.bound i _ hx).trans (le_add_of_nonneg_right (by have := h.error; positivity))
  | succ n ih =>
    obtain ⟨j, hji⟩ := g.backward i
    obtain ⟨x, hx, hu⟩ := ih j
    refine ⟨_, h.image hji hx, (h.push hji x hx).trans ?_⟩
    rw [pow_succ]
    linarith [h.error]

lemma quiet (h : g.Tracks A G f e η τ c) (ha : A.Room p r e) (i : S) :
    ∃ x, g.Quiet A f τ i x := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1 : ℝ)/4 < 1)
  have ht : Tendsto (fun n : ℕ => (1/4)^n * η) atTop (𝓝 0) := by
    simpa using he.mul_const η
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (half_pos h.error))).exists
  obtain ⟨x, hx, hu⟩ := h.seed ha n i
  exact ⟨x, hx, by linarith⟩

lemma keep (h : g.Tracks A G f e η τ c) (hij : g.join i j)
    (x : ℂ) (hx : g.Quiet A f τ i x) : g.Quiet A f τ j (G j x) :=
  ⟨h.image hij hx.1, (h.push hij x hx.1).trans (by linarith [hx.2, h.error])⟩

lemma transport (h : g.Tracks A G f e η τ c) (hij : g.join i j)
    (hx : Cloud (g.Quiet A f τ i) n s) : Cloud (g.Quiet A f τ j) n (c * s) :=
  hx.map (G j) h.positive (h.keep hij) (fun x hx y hy => h.lower hij hij x hx.1 y hy.1)

end Tracks
end HolomorphicOverlaps.Arena
