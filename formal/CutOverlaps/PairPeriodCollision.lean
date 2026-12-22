import CutOverlaps.PairPeriodPoints

/-! The two long periodic words may depend on the required
length threshold. Their common reading may also depend on it. -/

noncomputable section
open Set Filter Topology Function
namespace CutOverlaps.Line.Period
open Components Swap

def Pairs (g P : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ m > n, ∃ z ∈ segment, ∃ w ∈ segment,
    (g^[n] ∘ P) z = z ∧ (g^[m] ∘ P) w = w ∧ value g P c n z = value g P c m w

structure Branch (g : ℝ → ℝ) : Prop where
  forward : MapsTo g segment segment
  smooth : Regular g
  small : ∀ x ∈ segment, |deriv g x| < 1

variable {g P : ℝ → ℝ} {c : ℝ} {x : ℕ → ℝ}
    (G : Branch g) (T : Branch P)

theorem letter {A : Type*} {f : A → ℝ → ℝ} (s : Interval f) (i : A) : Branch (f i) :=
  ⟨s.forward i,Swap.letter s i,fun y hy => (s.slope i y hy).2⟩

theorem Branch.compose (G : Branch g) (T : Branch P) : Branch (g ∘ P) := by
  refine ⟨G.forward.comp T.forward,G.smooth.compose T.smooth T.forward,?_⟩
  intro z hz
  rw [deriv_comp z (G.smooth.diff (T.forward hz)) (T.smooth.diff hz),abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (G.small _ (T.forward hz)).le).trans_lt
    (T.small _ hz)

theorem Branch.powers (G : Branch g) (T : Branch P) (n : ℕ) : Branch (g^[n] ∘ P) := by
  induction n with
  | zero => exact T
  | succ n ih =>
    rw [iterate_succ',comp_assoc]
    exact G.compose ih

theorem Branch.fixed_unique (G : Branch g) {z w : ℝ}
    (hz : z ∈ segment) (hw : w ∈ segment) (fz : g z = z) (fw : g w = w) : z = w := by
  have pair := @real_pair segment g (convex_Icc _ _) G.smooth.smooth G.smooth.nz G.small
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have less := (pair hz hw lt).2
    rw [fz,fw] at less
    exact lt_irrefl _ less
  have less := (pair hw hz gt).2
  rw [fz,fw] at less
  exact lt_irrefl _ less

include G T in
theorem late_unequal (pts : Points g P x) (D : ℝ)
    (strict : ∀ᶠ n in atTop, ∀ m > n, |series g P c x m-D| < |series g P c x n-D|) :
    ¬ Pairs g P c := by
  intro pairs
  obtain ⟨N,high⟩ := eventually_atTop.mp strict
  obtain ⟨n,hn,m,hm,z,hz,w,hw,fz,fw,same⟩ := pairs N
  have eqz := (G.powers T n).fixed_unique hz (pts n).1 fz (pts n).2
  have eqw := (G.powers T m).fixed_unique hw (pts m).1 fw (pts m).2
  rw [eqz,eqw] at same
  have bad := high n hn m hm
  unfold series at bad
  rw [same] at bad
  exact lt_irrefl _ bad

end CutOverlaps.Line.Period
