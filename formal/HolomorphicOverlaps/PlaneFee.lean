import HolomorphicOverlaps.PlaneLiving

/-!
# A single positive information threshold for the chosen comparison lists
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {ι κ I U : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}
  {δ e a η B M α d : ℝ} {m : ℕ} {c : Coding ι U m}

structure Threshold (W : κ → List (Packet ι)) (α d : ℝ) : Prop where
  floor : 0 < α
  positive : 0 < d
  size : α * d ≤ 4
  length : ∀ s, 2 * ((W s).length : ℝ) * d ≤ 1 / 10

lemma threshold [Finite κ] (W : κ → List (Packet ι)) (ha : 0 < α) :
    ∃ d, Threshold W α d := by
  have small (u v : ℝ) (hv : 0 < v) : ∀ᶠ d : ℝ in 𝓝[>] 0, u * d ≤ v := by
    have h : Continuous (fun d : ℝ => u * d) := continuous_const.mul continuous_id
    exact (h.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (ge_mem_nhds (by simpa using hv : u * 0 < v))
  have hl : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ s, 2 * ((W s).length : ℝ) * d ≤ 1 / 10 :=
    eventually_all.mpr (fun s => small _ _ (by norm_num))
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, hα, hs⟩ := (hpos.and ((small α 4 (by norm_num)).and hl)).exists
  exact ⟨d, ha, hd, hα, hs⟩

variable [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ}
  {E : I → Prop} {C N : Cut I} {T : Transition w₀ E C N U}
  {S R P Q : I → ℂ → ℂ} {ε : ℝ} {r : ℕ}

def NoCore (E : I → Prop) (N : Cut I) (A : Layout κ) (b : κ → κ)
    (W : κ → List (Packet ι)) (R : I → ℂ → ℂ) (e τ : ℝ) (u : Bool → κ) (r : ℕ) : Prop :=
  ∀ F : κ → PartialEquiv I I, Living E N F → Intertwines A b W F R e τ →
    ¬ short (F ∘ u) r

theorem Control.obstructed (g : Control D L φ c W e η B M)
    (h : GuardDomain Ω D L φ) (hw : DiskAction Ω φ D L δ m A b e a W)
    (hn : ∀ s, W s ≠ []) (ht : Threshold W α d)
    (hr : CloseOn D R η) (hs : Representatives T D L (c.map φ) S R P Q ε)
    (hmin : ∀ i, α ≤ T.q i) (hR : 2 ^ r * Fintype.card I < 3 ^ r)
    (u : Bool → κ) (hno : NoCore E N A b W R e (M * ε) u r) :
    T.Obstructed ((α * d) ^ 2 / 16) := by
  refine ⟨r, fun s => reports c (W (u s)), α, d, hR, ht.floor, ht.positive,
    ht.size, hmin, ?_, le_rfl, ?_⟩
  · intro s
    simpa only [reports, List.length_map] using ht.length (u s)
  · intro f hf
    exact hno (graph W c f) (living c f hf hn) (g.intertwines h hw hr hs f hf)

end HolomorphicOverlaps.Packet
