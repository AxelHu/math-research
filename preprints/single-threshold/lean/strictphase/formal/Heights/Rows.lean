import Heights.Clock

/-! # The proper and the full rank clocks with exact word Jacobians -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Rows

open RowWalk Address Projection Irreducible Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix I}

def rise (p : Measure L) (A : L → InvertibleMatrix I) (X : Frame I r) (i : L) :=
  log (X.jacobian (A i)) - log (p.real {i})

def levels (p : Measure L) [IsProbabilityMeasure p] (A : L → InvertibleMatrix I) (r : ℕ) :=
  (directions p (update (r := r) A)).lift (rise p A)

set_option maxHeartbeats 700000 in
theorem proper_clock (hp : ∀ i, 0 < p.real {i}) (hr : 0 < r) (hu : r < Fintype.card I)
    (hs : Strong (fun i ↦ forward r (A i)))
    (hprox : ∃ w, Escape.Proximal (product (fun i ↦ forward r (A i)) w))
    (hc : Critical p A r) (X : Frame I r) :
    Nonempty (Clock (levels p A r) Prod.snd) := by
  obtain ⟨_,⟨test⟩⟩ := Escape.exterior_test hp hr hu hs hprox
  let T := rowAction r A
  let g := RowWalk.increment p T Frame.blade
  have he : (rise p A (r := r)) = g := by
    funext Y i
    rw [rise,Y.jacobian_eq]
    rfl
  unfold levels
  rw [he]
  have h : Motion T Frame.blade (update A) := actual r A
  obtain ⟨α,q,K,_,ha,_,_,_,mix⟩ := test.synchronize h
  have h₁ := mix.critical (speed_nn T) (h.variation ha) (test.drift h hc.rows X)
  obtain ⟨C,hC,hf⟩ := mix.second_lip (speed_nn T) (envelope_nn p T) h.bounded
    (h.variation ha) h₁
  obtain ⟨a,_,h₂⟩ := mix.limit hC hf X
  have hv := Chain.positive_irreducible X (fun i ↦ ⟨_,hp i,fun _ ↦ le_rfl⟩)
    h₁ h₂ (RowWalk.paid p T) Frame.blade Frame.unit (h.paid_act hp) (proper_dim hr hu)
    (paid_strong hp (row_strong A hs)) (paid_limit hp (test.rank_limit X.unit))
  exact clock_of_decay _ g (envelope_nn p T) h.bounded h₁ hv h₂

lemma realized (hp : ∀ i, 0 < p.real {i}) (A : L → InvertibleMatrix I)
    {n : ℕ} (w : Word L n) (X : Frame I r) (t : ℝ) :
    jac (levels p A r) Prod.snd (X,t) w = X.jacobian (matrices A w) := by
  induction n generalizing X t with
  | zero =>
    rw [jac,matrices,Frame.jacobian_eq,pull_one,LinearMap.id_apply,X.unit]
  | succ n ih =>
    rw [jac,matrices,X.split]
    change p.real {w 0} * exp (t + rise p A X (w 0) - t) *
      jac (levels p A r) Prod.snd (X.evolve (A (w 0)),t+rise p A X (w 0)) (Fin.tail w) = _
    rw [ih,add_sub_cancel_left,rise,exp_sub,exp_log (X.jacobian_pos _),exp_log (hp _),
      mul_div_cancel₀ _ (hp _).ne']

end Rows

section Full

open RowWalk Address Projection Irreducible Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix I}

lemma square_frame (he : r = Fintype.card I) (X : Frame I r) (B : InvertibleMatrix I) :
    X.jacobian B = |B.val.det| := by
  have hh := (Matrix.mul_eq_one_comm_of_card_eq (Fin r) I ℝ (by rw [Fintype.card_fin,he])).mp X.orth
  have eq := Matrix.det_one_add_mul_comm X.matᵀ ((B.val * B.valᵀ - 1) * X.mat)
  rw [Matrix.mul_assoc _ X.mat X.matᵀ,hh,Matrix.mul_one,add_comm (1 : Matrix I I ℝ),
    sub_add_cancel,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,X.orth,
    add_comm (1 : Matrix (Fin r) (Fin r) ℝ),sub_add_cancel] at eq
  unfold Frame.jacobian
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  rw [Matrix.det_mul,Matrix.det_transpose] at eq
  simpa only [Matrix.mul_assoc,pow_two] using eq

theorem full_clock (hp : ∀ i, 0 < p.real {i}) (he : r = Fintype.card I)
    (hc : ∑ i, p.real {i} * (log |(A i).val.det| - log (p.real {i})) = 0)
    (hn : ∃ i, log |(A i).val.det| - log (p.real {i}) ≠ 0) :
    Nonempty (Clock (levels p A r) Prod.snd) := by
  let δ := fun i ↦ log |(A i).val.det| - log (p.real {i})
  let P := directions p (update (r := r) A)
  let g := rise p (r := r) A
  let ψ := fun (_ : Frame I r) ↦ (0:ℝ)
  have eq (X : Frame I r) (i : L) : P.increment g ψ X i = δ i := by
    simp [Chain.increment,g,rise,square_frame he,ψ,δ]
  have hj : 0 ≤ Row.jump δ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have w := P.lift_walk g ψ (le_refl 0) hj (fun _ ↦ le_of_eq (abs_zero)) (by
    intro X
    simp only [eq]
    exact hc) (by
    intro X i
    rw [eq]
    exact Finset.single_le_sum (f := fun j ↦ |δ j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hv := Row.spread_pos (δ := δ) hp hn
  refine ⟨⟨_,_,_,1,_,w,?_,hv⟩⟩
  intro s
  change Row.spread _ δ ≤ (P.lift g).atTime
    (fun t ↦ (Chain.raised ψ t - Chain.raised ψ s)^2) 1 s
  simp only [Chain.atTime,Chain.step,P.jump_eq,eq]
  exact le_rfl

end Full

end Heights
end
