import AnalyticOverlaps.FieldCross

/-!
# Composition and inversion on compact sets

Intermediate points are tested in one larger compact subset. In
particular the local inverse statement applies at the moving point.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

def chain (A B : MapSeq) : MapSeq := fun j => A j ∘ B j

variable {Ω : Set ℂ} {A B U V : MapSeq} {T S : ℕ → ℂ} {f g : ℂ → ℂ}

lemma LocalInverse.after (ha : LocalInverse Ω U A) (hb : LocalInverse Ω V B)
    (hB : AnalyticLimit Ω B id) (ho : IsOpen Ω) :
    LocalInverse Ω (chain V U) (chain A B) := by
  intro K hc hk
  obtain ⟨L, hL, hl, hm⟩ := hB.limit.near ho hc hk
  filter_upwards [ha L hL hl, hb K hc hk, hm] with j hu hv hs z hz
  change V j (U j (A j (B j z))) = z
  rw [hu (hs hz), hv hz]

lemma LocalInverse.joint (ha : LocalInverse Ω U A) (ho : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) :
    ∀ᶠ p : ℕ × ℂ in moving x, U p.1 (A p.1 p.2) = p.2 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hk : closedBall x (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith : r / 2 < r)).trans hsub
  have hf : Tendsto Prod.fst (moving x) atTop := tendsto_fst
  have hs : Tendsto Prod.snd (moving x) (𝓝 x) := tendsto_snd
  filter_upwards [hf.eventually (ha _ (isCompact_closedBall _ _) hk),
    hs.eventually (closedBall_mem_nhds x (by positivity : 0 < r / 2))] with p hp hp'
  exact hp hp'

/-- The letters are applied in the order A, B, U, V. -/
def commutator (A B U V : MapSeq) := chain (chain V U) (chain B A)

lemma Motion.commutator_inverse (ha : Motion Ω A U T f) (hb : Motion Ω B V S g)
    (ho : IsOpen Ω) :
    LocalInverse Ω (commutator B A V U) (commutator A B U V) := by
  have h₁ := hb.right.after ha.right (ha.backward.identity ho) ho
  have h₂ := hb.left.after ha.left (ha.forward.identity ho) ho
  exact h₁.after h₂ ((hb.forward.identity ho).compose_id (ha.forward.identity ho) ho) ho

lemma commutator_identity {j : ℕ} {z : ℂ} (A B U V : MapSeq) (T S : ℕ → ℂ)
    (h : chain V U j (chain A B j z) = z) :
    velocity (commutator A B U V) (fun j => T j * S j) j z =
      cross A B T S j z * dslope (chain V U j) (chain A B j z) (chain B A j z) := by
  have he := sub_smul_dslope (chain V U j) (chain A B j z) (chain B A j z)
  rw [smul_eq_mul, h] at he
  change (chain V U j (chain B A j z) - z) / (T j * S j) =
    (chain B A j z - chain A B j z) / (T j * S j) * _
  rw [div_mul_eq_mul_div, he]

end AnalyticOverlaps.Field
