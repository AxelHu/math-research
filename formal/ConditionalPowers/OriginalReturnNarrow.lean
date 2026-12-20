import ConditionalPowers.OriginalReturnClass

/-! Uniform approximation by actual synchronized similarities. The duration
overrun is uniform in the target, point, and choice of coding. The optional
finite label can implement the return group component homomorphism. -/

noncomputable section
open Set Real Filter Topology
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies RealStopGeometry OriginalReturnWords OriginalReturnGeometry
open ResonantClocks.Resonance
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (S : Base F)

theorem crossings {t : ℝ} (ht : 0 < t) {x : Space S} (hx : x ∈ carrier S) :
    ∃ w : Words S.A, Window S.d w t S.up ∧
      ∃ y ∈ carrier S, applyWord S w y = x := by
  obtain ⟨z,rfl⟩ := hx
  choose n hn using fun i => crossing (S.d i) S.lo_pos (S.d_lo i) (S.d_up i) ht (z i)
  let w : Words S.A := fun i => initial (n i) (z i)
  choose y hy he using fun i => through (S.L i) (S.b i) (S.E i) (S.recurse i) (n i) (z i)
  exact ⟨w,hn,y,(mem_iff S y).mpr hy,funext he⟩

variable [Nonempty S.J] {Q : Type*} [Group Q] [Finite Q]

theorem narrow (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x ∈ carrier S,
      ∃ w : Block S, χ.read w.letters = 1 ∧ t ≤ w.time ∧ w.time ≤ t+C ∧
        ∀ y ∈ carrier S, dist (applyWord S w.letters y) x ≤ exp (-t) * (2*S.R) := by
  obtain ⟨C,hC,h⟩ := χ.connector (fun i a => S.lo_pos.trans_le (S.d_lo i a)) hc S.up_nonneg
  refine ⟨C,hC,?_⟩
  intro t ht x hx
  obtain ⟨u,hu,z,hz,e⟩ := crossings S ht hx
  obtain ⟨v,s,hs,hs',he,hr⟩ := h u t ht hu
  refine ⟨⟨join u v,s,ht.trans_le hs,he⟩,hr,hs,hs',?_⟩
  intro y hy
  change dist (applyWord S (join u v) y) x ≤ _
  rw [concatenate,←e]
  exact (shrink S (fun i => (hu i).1) _ z).trans
    (mul_le_mul_of_nonneg_left (diameter S (stable S v hy) hz) (exp_pos _).le)

theorem arbitrarily_small (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q)
    {x : Space S} (hx : x ∈ carrier S) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Block S, χ.read w.letters = 1 ∧
      ∀ y ∈ carrier S, dist (applyWord S w.letters y) x < ε := by
  obtain ⟨_,_,h⟩ := narrow S hc χ
  have hlim : Tendsto (fun t : ℝ => exp (-t) * (2*S.R)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (2*S.R)
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hε))).exists
  obtain ⟨w,hw,_,_,hy⟩ := h t ht x hx
  exact ⟨w,hw,fun y hmem => (hy y hmem).trans_lt ht'⟩

end ConditionalPowers.OriginalReturnClass
