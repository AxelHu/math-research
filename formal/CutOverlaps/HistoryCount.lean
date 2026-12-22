import CutOverlaps.HistoryProbe

/-! Count the actual fillings of a first-return section from one-path
analytic tests. Witnesses are chosen existentially on each filling.
The proof does not charge their multiplicity. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
  {U : Type} {a K ℓ r N n s l : ℕ} {Ω O : Set ℂ} {φ : A → ℂ → ℂ}
  {f : A → Action X} {g : Extension f Y} {B₀ T₀ δ η B T rate : ℝ}

structure PairTest (g : Extension f Y) (B : ℝ) (N n s l : ℕ) (x y : Path A) : Prop where
  targets : ∀ j < l+2, dist (part f (j*s) n x) (part f (j*s) n y) ≤ tolerance (magnitude N)
  guards : ∀ j < l+1, block (j*s+n) (s-n) x = block (j*s+n) (s-n) y
  first : firstReturn (returns g B (magnitude N) n s x y) (l+2)

variable [Fintype A] [Fintype U] [DecidableEq U] [Nonempty U]

theorem count_fillings (a₀ : A) (e : Word A ℓ ≃ U)
    (est : Estimate Ω O φ (codec a₀ e) (Fintype.card U : ℝ)⁻¹ B₀ T₀ δ η rate)
    (hB : B₀ ≤ B) (hT : T₀ ≤ T)
    (hℓ : 0 < ℓ) (hr : 0 < r) (ha : 0 < a) (hn : n = a*rawLength ℓ r)
    (hs : s = (K+1)*n)
    (tests : ∀ x y, PairTest g B N n s l x y → ∃ R, Probe Ω O φ η B T δ n s l ℓ x y R)
    (v : Alternatives A n l) (S : Finset (Fin (slots a K l))) (hS : S ⊆ guardSlots a K l)
    (z : Path A) :
    ((fillings ℓ r S z (successful g B N n s l v)).card:ℝ) /
      ((Fintype.card A:ℝ)^ℓ)^S.card ≤ (2:ℝ)^(-rate * S.card) := by
  classical
  let D := fillings ℓ r S z (successful g B N n s l v)
  have hm : 0 < slots a K l := by unfold slots; positivity
  let t := timing S hm hℓ hr
  have tr : Tracks n s l t := tracked hS hm hℓ hr hn hs
  rcases D.eq_empty_or_nonempty with empty|⟨v₀,hv₀⟩
  · change (D.card:ℝ) / _ ≤ _
    rw [empty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  obtain ⟨_,x₀,⟨y₀,eq₀,_,guards₀,_⟩,fixed₀,_⟩ := Finset.mem_filter.mp hv₀
  let p := prescribed t x₀ y₀
  let E := D.map (assignment S e).toEmbedding
  have runs : ∀ w ∈ E, ∃ R, Run Ω O φ (codec a₀ e) t p η B T δ w R := by
    intro w h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨_,x,⟨y,eq,targets,guards,first⟩,fixed,reads⟩ := Finset.mem_filter.mp hu
    obtain ⟨R,hy⟩ := tests x y ⟨targets,guards,first⟩
    refine ⟨_,hy.run _ (assignment S e u) tr guards ?_ ?_⟩
    · have hs' : n ≤ s := by rw [hs]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos K)
      exact fixed_interval hm hℓ hr hs' tr.length fixed fixed₀ eq eq₀ guards guards₀
    · intro i
      rw [show t.start i.val = offset ℓ r (index S i).val from timing_at S hm hℓ hr i]
      exact decoded S a₀ e reads i
  have result := count est hℓ hB hT E runs
  have hcard : Fintype.card U = Fintype.card A ^ ℓ := by
    rw [← Fintype.card_congr e]
    simp [Word]
  rw [show E.card = D.card from Finset.card_map _, hcard, Nat.cast_pow] at result
  exact result

theorem from_probes (a₀ : A) (e : Word A ℓ ≃ U)
    (est : Estimate Ω O φ (codec a₀ e) (Fintype.card U : ℝ)⁻¹ B₀ T₀ δ η rate)
    (hB : B₀ ≤ B) (hT : T₀ ≤ T)
    (hℓ : 0 < ℓ) (hr : 0 < r) (ha : 0 < a) (hn : n = a*rawLength ℓ r)
    (tests : ∀ l, spanLength n ((K+1)*n) (l+2) ≤ N → ∀ x y,
      PairTest g B N n ((K+1)*n) l x y →
      ∃ R, Probe Ω O φ η B T δ n ((K+1)*n) l ℓ x y R) :
    CountsAt g B rate N n ℓ r a K := by
  intro l len v S hS z
  exact count_fillings a₀ e est hB hT hℓ hr ha hn rfl (tests l len) v S hS z

end CutOverlaps.History
