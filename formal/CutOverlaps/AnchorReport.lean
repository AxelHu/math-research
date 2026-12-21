import CutOverlaps.AnchorEntropy

/-! A starting label on spelling rows. The length of the shared
suffix and the gain over the Lyapunov speed are fixed positive
fractions. The full product is controlled on the inner domain. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components Angles Phase Cells Decision TestGeometry

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

omit [MeasurableSingletonClass A] [Fintype A] [Fintype K] [CompactSpace I] in
theorem distinct (moves : Avoid.Moving r.inner) :
    ∃ u v, (s.point v:𝕜) ≠ s.point u := by
  by_contra! same
  let x := Classical.arbitrary (Path A)
  apply moves
  refine ⟨s.point x,fun i => ?_⟩
  have w := s.step (fun _ => i)
  rw [show s.point (shift 1 (fun _ => i)) = s.point x from Subtype.ext (same x _),
    show s.point (fun _ => i) = s.point x from Subtype.ext (same x _)] at w
  exact w

def Terminal (l : ℝ) (n : ℕ) (R : Cells (Path A)) : Prop :=
  let m := Signal.linearLevel l n
  R.refines (Grid.moved (words A m) (n-m))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

include d in
theorem start (moves : Avoid.Moving r.inner) {ε : ℝ} (pos : 0 < ε) :
    ∃ (l b : ℝ) (R : ℕ → Cells (Path A)),
      0 < l ∧ l < 1 ∧ s.lyapunov p < b ∧
      ∀ᶠ n : ℕ in atTop, (words A n).refines (R n) ∧ Terminal l n (R n) ∧
        Accurate r.inner n (R n) (tolerance (b*n)) ∧
        entropyOf p (R n) ≤ (s.projectionEntropy p+ε)*n := by
  obtain ⟨u,v,sep⟩ := distinct s moves
  have live : I.Nonempty := ⟨_,(s.point u).property⟩
  have speed := s.lyapunov_positive d live (Subset.refl _) p
  obtain ⟨ν,hν,decay⟩ := decay_exponent d.small.1 d.small.2
  obtain ⟨l,a,b,c,w,hl,short,ha,below,above,bc,hw,gap,room,funds⟩ :=
    Anchor.choose (s.ratio p) (Grid.symbolBits (Fintype.card A)) (Fintype.card K) hν speed pos
  have hc := (speed.trans above).trans bc
  rw [Presentation.ratio,div_mul_cancel₀ _ speed.ne'] at funds
  have entropy := entropy_bound s d p u v hl ha below hc hw gap funds
  let M := amplification d (s.point u) (s.point v)
  have nn : 0 ≤ M := amplification_nn d _ _
  have mesh := pay_mesh bc ((3+4*M)*2) (by positivity)
  have fine := rate_bound d hν decay hc.le room
  let m := Signal.linearLevel l
  refine ⟨l,b,fun n => code s u v a n (n-m n) (m n) (Signal.linearLevel c n),
    hl,short,above,?_⟩
  filter_upwards [suffix_size short hl.le,entropy,mesh,fine] with n fit price pay good
  have len : n-m n + m n = n := Nat.sub_add_cancel fit
  rw [mul_assoc] at pay
  exact ⟨spelled _ _ len _ _ _,fun _ _ hit => hit.1.2,accurate s d sep len good pay,price⟩

end CutOverlaps.Anchor
