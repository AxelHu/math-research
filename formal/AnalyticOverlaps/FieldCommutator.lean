import AnalyticOverlaps.FieldPairing

/-!
# Commutators of two-sided holomorphic motions

The proof uses first-order information for the two families and exact
local inverses. It works for arbitrarily unrelated step sizes and
orientations. The resulting mixed step is their signed product.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {Ω : Set ℂ} {A B U V : MapSeq} {T S : ℕ → ℂ} {f g : ℂ → ℂ}

lemma Motion.commutator_tangent (ha : Motion Ω A U T f) (hb : Motion Ω B V S g)
    (ho : IsOpen Ω) :
    Tangent Ω (commutator A B U V) (fun j => T j * S j) (bracket f g) := by
  have ha' := ha.forward.identity ho
  have hb' := hb.forward.identity ho
  have hn := (hb.backward.identity ho).compose_id (ha.backward.identity ho) ho
  have hl := hb'.compose_id ha' ho
  have hm := ha'.compose_id hb' ho
  have hinv := ha.left.after hb.left hb' ho
  have hf := (ha.forward.normalized ho).analytic
  have hg := (hb.forward.normalized ho).analytic
  have han : AnalyticOnNhd ℂ (bracket f g) Ω :=
    (hf.mul hg.deriv).sub (hg.mul hf.deriv)
  refine ⟨by simpa only [zero_mul] using ha.forward.small.mul hb.forward.small,
    (ha.forward.nonzero.and hb.forward.nonzero).mono (fun _ hj => mul_ne_zero hj.1 hj.2),
    (hn.compose_id hl ho).eventually, localLimit_of_joint ho han ?_⟩
  intro x hx
  have hcross := ha.forward.cross_limit hb.forward ho hx
  have hslope := hn.divided ho hx tendsto_fst (hm.joint ho hx) (hl.joint ho hx)
  rw [(hasDerivAt_id x).deriv] at hslope
  have ht := hcross.mul hslope
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hinv.joint ho hx] with p hp
  exact (commutator_identity A B U V T S hp).symm

lemma Tangent.negate (h : Tangent Ω A T f) :
    Tangent Ω A (fun j => -T j) (fun z => -f z) := by
  refine ⟨by simpa only [neg_zero] using h.small.neg,
    h.nonzero.mono (fun _ hj => neg_ne_zero.mpr hj), h.analytic, ?_⟩
  intro K hc hk
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (h.first K hc hk)) ε hε] with j hj z hz
  simpa only [velocity, div_neg, dist_neg_neg] using hj z hz

theorem Motion.lie (ha : Motion Ω A U T f) (hb : Motion Ω B V S g)
    (ho : IsOpen Ω) :
    Motion Ω (commutator A B U V) (commutator B A V U)
      (fun j => T j * S j) (bracket f g) := by
  refine ⟨ha.commutator_tangent hb ho, ?_, ha.commutator_inverse hb ho,
    hb.commutator_inverse ha ho, ?_⟩
  · have ht := (hb.commutator_tangent ha ho).negate
    rw [show (fun j => -(S j * T j)) = (fun j => -(T j * S j)) by
      funext j; rw [mul_comm]]
      at ht
    rw [show (fun z => -bracket g f z) = bracket f g by
      funext z; simp only [bracket, neg_sub]] at ht
    exact ht
  · filter_upwards [ha.real, hb.real] with j ha' hb'
    simp [Complex.mul_im, ha', hb']

end AnalyticOverlaps.Field
