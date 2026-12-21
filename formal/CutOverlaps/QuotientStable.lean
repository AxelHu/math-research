import CutOverlaps.QuotientBlock

/-! A common typical set for every nearby linear map, with
an arbitrarily large fixed radius. This controls all small
subsets simultaneously, before choosing the moving direction. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

def stable (Q : Endo K) (b : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 0 < C → ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
    ∃ G : Set (Path A), MeasurableSet G ∧ p.law.real Gᶜ ≤ η ∧
      ∀ B : Endo K, ‖Q-B‖ ≤ δ → thin p.law (shadow r norm B) G k C b

theorem stable_quotient (hp : p.Positive) {Q : Endo K} (inv : respects s Q)
    (cpt : ‖Q‖ ≤ 1) {D b : ℝ}
    (dim : Ball.Exact (p.law.map (shadow r norm Q)) D) (below : b < D) :
    stable p r norm Q b := by
  rcases le_or_gt b 0 with zero|pos
  · refine ⟨1,one_pos,fun C _ η pe => ?_⟩
    filter_upwards with k
    refine ⟨Set.univ,MeasurableSet.univ,by simp [pe.le],fun B _ S _ _ => ?_⟩
    have h := tolerance_anti (mul_nonpos_of_nonpos_of_nonneg zero (Nat.cast_nonneg k))
    rw [show tolerance 0 = 1 by simp [tolerance]] at h
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans h
  obtain ⟨a,d,L,live,pl,speed,t,slack⟩ := choose_block r norm p pos below dim
  let g := ticket (a := a) r norm p Q d t
  refine ⟨period d,period_pos _,?_⟩
  intro C _ η pe
  obtain ⟨e,large⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  let G := funded g p s L (d+e) b 0
  have meas (k) : MeasurableSet (G k) := funded_meas g p s L _ _ _ k
  have low := typically_funded g p r live
    (ticket_nonneg r norm p hp cpt d t) pl speed pos.le slack (d+e) 0
  have small := rare_events p.law (B := fun k => (G k)ᶜ) (fun k => (meas k).compl)
    (low.mono fun _ hx => hx.mono fun _ hy => not_not.mpr hy)
  filter_upwards [small.eventually_lt_const pe] with k hk
  refine ⟨G k,meas k,hk.le,?_⟩
  intro B close S inside near
  apply Past.tree_mass g p (m := k/L)
  · exact branch_narrow r norm inv cpt close large.le g
      (fun _ h => ticket_narrow r norm p hp h t) S (fun _ h => (inside h).1) near
  intro x hx
  have h := (inside hx).2
  rwa [zero_add] at h

end CutOverlaps.Dictionary.Past.Quotient
