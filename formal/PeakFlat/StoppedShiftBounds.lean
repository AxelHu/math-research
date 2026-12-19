import PeakFlat.StoppedArrayTransport
import Mathlib.Tactic

/-! The actual offset of every prefix, not only almost surely, satisfies
the normalized geometric bound, even when the contraction ratios and
prefix depths vary from one occurrence to another. -/
noncomputable section
namespace PeakFlat.StoppedShiftBounds
open ActualStoppedLaw FirstStoppedMixture StoppedArrayTransport
open scoped ENNReal

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem leaves_offset_le_of_contraction {M : ℕ}
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    {β R : ℝ} (hR : 0≤R)
    (hA : ∀ i,‖A i‖≤β) (hw : ∀ i,‖w i‖≤(1-β)*R)
    (stop : AffineState V W→Bool) (n : ℕ) (s : AffineState V W) :
    ∀ q ∈ stoppedLeaves stop (branch p A w r) n s,
      ‖q.2.offset‖+R*‖q.2.linear‖≤‖s.offset‖+R*‖s.linear‖ := by
  have hTransition (u : AffineState V W) (i : Fin M) :
      ‖(next u (A i) (w i) (r i)).offset‖+R*‖(next u (A i) (w i) (r i)).linear‖ ≤
        ‖u.offset‖+R*‖u.linear‖ := by
    have H : ‖u.linear (w i)+u.offset‖≤‖u.linear‖*((1-β)*R)+‖u.offset‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((u.linear.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _))) le_rfl)
    have G : ‖u.linear.comp (A i)‖≤‖u.linear‖*β :=
      (u.linear.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _))
    change ‖u.linear (w i)+u.offset‖+R*‖u.linear.comp (A i)‖≤‖u.offset‖+R*‖u.linear‖
    linarith only [H,mul_le_mul_of_nonneg_left G hR]
  induction n generalizing s with
  | zero =>
    intro q hq
    simp [stoppedLeaves] at hq
    subst q
    exact le_rfl
  | succ n ih =>
    intro u hu
    cases hs : stop s with
    | true =>
      simp [stoppedLeaves,hs] at hu
      subst u
      exact le_rfl
    | false =>
      simp only [stoppedLeaves,hs,Bool.false_eq_true,if_false,List.mem_flatMap,List.mem_map] at hu
      obtain ⟨q,hq,z,hz,rfl⟩ := hu
      obtain ⟨i,rfl⟩ : ∃ i : Fin M,(p i,next s (A i) (w i) (r i))=q :=
        List.mem_ofFn.mp hq
      exact (ih _ _ hz).trans (hTransition s i)

theorem prefix_offset_norm {I : Type*} {M : ℕ}
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    {β R : ℝ} (hR : 0≤R) (hA : ∀ i,‖A i‖≤β) (hw : ∀ i,‖w i‖≤(1-β)*R)
    (L : I→V→L[ℝ] W) (initial : I→ℝ) (N : ℕ) (ρ : ℝ) (i : I)
    (j : Fin (prefixRows p A w r L initial N ρ i).length) :
    ‖((prefixRows p A w r L initial N ρ i).get j).2.offset‖≤R*‖L i‖ := by
  have H := leaves_offset_le_of_contraction p A w r hR hA hw
    (fun s=>decide (s.scale≤ρ)) N ⟨L i,0,initial i⟩ _
    (List.get_mem (prefixRows p A w r L initial N ρ i) j)
  change ‖((prefixRows p A w r L initial N ρ i).get j).2.offset‖+
    R*‖((prefixRows p A w r L initial N ρ i).get j).2.linear‖ ≤ ‖(0:W)‖+R*‖L i‖ at H
  linarith only [H,(norm_zero : ‖(0:W)‖=0),mul_nonneg hR (norm_nonneg ((prefixRows p A w r L initial N ρ i).get j).2.linear)]

#print axioms prefix_offset_norm
end PeakFlat.StoppedShiftBounds
