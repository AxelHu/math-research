import CutOverlaps.RealComparison

/-! Remote tests need only ordinary initial accuracy in the
complex model. At the finer input scale the recovery uses
the real presentation. The point grid is unchanged. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Lift.Comparison
open Components Phase Geometric Grid

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ} {r : Realized f I Unit} {q : Realized g J Unit}
    {p : Process A} {θ : ℝ} {ν : ι → Measure (Future A)}
    {ε η β : ℝ} {b D N : ℕ} {e : Ends p ν ε η} {F V : Cells (Path A)}
    (h : Comparison r q)

include h

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem linear (D : ℕ) (positive : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, ∀ F : Cells (Path A),
      Accurate r.system.inner b F (tolerance (magnitude N / 2)) →
      Accurate q.system.inner b F (period (2*(D*N))) := by
  obtain ⟨K,_,lift⟩ := h.toAligned.lift_accuracy
  filter_upwards [eventually_ge_atTop (4*(K*D+1))] with N large
  have hn : 0 < N := by omega
  intro b F acc
  apply lift _ (by positivity) b F
  intro x y eq z hz
  have near := (r.system.close _ _ _ (tolerance_pos _).le).mp (acc x y eq) _ (r.contains hz)
  refine near.trans (tolerance_anti ?_)
  rw [show K * (2 * (D*N)) = 2 * (K*D*N) by ring, Nat.cast_mul,Nat.cast_ofNat]
  linarith only [growth large]

theorem remote_sample (u : Sample p q.observation θ ν b N 4 D β)
    (d : Setup e b N β) (size : Geometric.width A ≤ D) (large : 4*(D+1) ≤ N)
    (word : (words A b).refines F)
    (initial : Accurate q.system.inner b F (period (2*(D*N))))
    (apart : Apart r.system.inner b V (tolerance (magnitude N ^ 4))) :
    Nonempty (Phase.Trial.{0,_,_,_,_} h.view θ e b N F V D β) := by
  have eq : magnitude (4*N) = magnitude N ^ 4 := by
    rw [Nat.mul_comm,magnitude,magnitude,pow_mul]
  have target : magnitude N ^ 4 ≤ magnitude (4*N) + (N:ℝ)*symbolBits (Fintype.card A) := by
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (bits_nonnegative A))
  have w := regular_window (by decide : 0 < 4) size large (by unfold magnitude; positivity) target
  obtain ⟨mark,hm,tests⟩ := u.offers d w word initial (h.apart apart)
  have grid : resolution 4 N = fine N := by
    rw [resolution,fine,←pow_mul,Nat.mul_comm]
  rw [grid] at tests
  exact ⟨⟨u.j,u.choose d,u.n,u.short,by exact_mod_cast u.len,mark,hm,tests⟩⟩

theorem remote (l : Law ι p q.observation θ 4) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ e : Ends p (selected p l.cuts l.k l.events) (l.β/16) η,
      Phase.Reports.{0,_,_,_,_} h.view θ e := by
  have positive : 0 < l.D := by
    have hs := l.size
    unfold Geometric.width at hs
    exact Nat.cast_pos.mp (lt_of_lt_of_le
      (add_pos_of_pos_of_nonneg zero_lt_one (bits_nonnegative A)) hs)
  filter_upwards [small_errors] with η small
  intro e
  refine ⟨l.D,l.β,l.pos,?_⟩
  filter_upwards [l.tests,eventually_ge_atTop (4*(l.D+1)),h.linear l.D positive] with N all large lift
  intro b size F V word _ acc apart
  obtain ⟨u⟩ := all b size (Or.inr rfl)
  exact h.remote_sample u ⟨l.pos,l.le,le_rfl,small,size,by omega⟩ l.size large word
    (lift b F acc) apart

end CutOverlaps.Lift.Comparison
