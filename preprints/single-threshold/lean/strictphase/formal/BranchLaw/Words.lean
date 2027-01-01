import BranchLaw.Model

/-! # Iterated coordinates, volumes and simultaneous expansions -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Word

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I}
    {ω : ℕ → L} {n : ℕ} {w : Word L n}
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} {b : L → Space I}

def follow (A : L → InvertibleMatrix I) : {n : ℕ} → Frame I r → Word L n → Frame I r
  | 0, X, _ => X
  | _+1, X, v => follow A (update A X (v 0)) (Fin.tail v)

def through (A : L → InvertibleMatrix I) (b : L → Space I) :
    {n : ℕ} → Frame I r → Word L n → Space (Fin r) ≃ᵐ Space (Fin r)
  | 0, _, _ => MeasurableEquiv.refl _
  | _+1, X, v => (through A b (update A X (v 0)) (Fin.tail v)).trans
      (branch A b X (v 0))

def weight (p : Measure L) (v : Word L n) := ∏ j, p.real {v j}

omit [Fintype L] [MeasurableSingletonClass L] in
lemma weight_cons (p : Measure L) (i : L) (v : Word L n) :
    weight p (n := n+1) (Fin.cons i v) = p.real {i} * weight p v := by
  simp only [weight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))] in
lemma projected_det (X : Frame I r) (i : L) (v : Word L n) :
    X.jacobian (matrices A (m := n+1) (Fin.cons i v)) =
      X.jacobian (A i) * (update A X i).jacobian (matrices A v) := by
  simp only [matrices,X.split,Fin.cons_zero,Fin.tail_cons]
  rfl

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma volume (X : Frame I r) (w : Word L n) :
    ν.map (through A b X w) = ENNReal.ofReal (X.jacobian (matrices A w))⁻¹ • ν := by
  induction n generalizing X with
  | zero =>
    rw [through,matrices,X.jacobian_eq,pull_one,LinearMap.id_apply,X.unit]
    simp
    exact Measure.map_id
  | succ n ih =>
    change ν.map ((branch A b X (w 0)) ∘
      (through A b (update A X (w 0)) (Fin.tail w))) = _
    rw [← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
      ih,Measure.map_smul,jacobian,smul_smul,matrices,X.split,_root_.mul_inv_rev,
      ENNReal.ofReal_mul (inv_pos.mpr (Frame.jacobian_pos _ _)).le]
    rfl

end Word

section Terms

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I}
    {ω : ℕ → L} {n : ℕ} {w : Word L n}
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} {b : L → Space I}
variable {F : Frame I r → Space (Fin r) → ℝ}

def term (p : Measure L) (A : L → InvertibleMatrix I) (b : L → Space I)
    (F : Frame I r → Space (Fin r) → ℝ) (X : Frame I r) (v : Word L n) (x : Space (Fin r)) :=
  weight p v / X.jacobian (matrices A v) * F (follow A X v) ((through A b X v).symm x)

omit [Fintype L] [MeasurableSingletonClass L] in
lemma term_empty (X : Frame I r) (v : Word L 0) (x : Space (Fin r)) :
    term p A b F X v x = F X x := by
  rw [term,matrices,X.jacobian_eq,pull_one,LinearMap.id_apply,X.unit]
  simp only [weight,Finset.univ_eq_empty,Finset.prod_empty,div_one,one_mul,follow,through]
  rfl

omit [Fintype L] [MeasurableSingletonClass L] in
lemma term_cons (X : Frame I r) (i : L) (v : Word L n) (x : Space (Fin r)) :
    term p A b F X (n := n+1) (Fin.cons i v) x =
      p.real {i} / X.jacobian (A i) *
        term p A b F (update A X i) v ((branch A b X i).symm x) := by
  rw [term,weight_cons,projected_det]
  simp only [follow,through,Fin.cons_zero,Fin.tail_cons]
  rw [mul_div_mul_comm,mul_assoc]
  rfl

omit [MeasurableSingletonClass L] in
lemma combine (X : Frame I r) (x : Space (Fin r))
    (h : F X x = ∑ i, p.real {i} / X.jacobian (A i) *
      F (update A X i) ((branch A b X i).symm x))
    (h' : ∀ i, F (update A X i) ((branch A b X i).symm x) =
      ∑ v : Word L n, term p A b F (update A X i) v ((branch A b X i).symm x)) :
    F X x = ∑ v : Word L (n+1), term p A b F X v x := by
  rw [h,← (Fin.consEquiv (fun _ : Fin (n+1) ↦ L)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h' i,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ (term_cons X i v x).symm

end Terms

section AllWords

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I}
    {ω : ℕ → L} {n : ℕ} {w : Word L n}
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} {b : L → Space I}
variable [MeasurableSpace (Space I)] {μ : Measure (L → Space I)}
    {F : Frame I r → (L → Space I) → Space (Fin r) → ℝ}

omit [MeasurableSingletonClass L] in
theorem expansion
    (h : ∀ X, ∀ᵐ b ∂μ, Split ν p A X b (fun W ↦ F W b)) (n : ℕ) (X : Frame I r) :
    ∀ᵐ b ∂μ, ∀ᵐ x ∂ν, F X b x =
      ∑ w : Word L n, term p A b (fun W ↦ F W b) X w x := by
  induction n generalizing X with
  | zero =>
    refine ae_of_all _ fun b ↦ ae_of_all _ fun x ↦ ?_
    rw [Fintype.sum_unique,term_empty]
  | succ n ih =>
    filter_upwards [h X,ae_all_iff.mpr (fun i ↦ ih (update A X i))] with b hb hchild
    have hh (i : L) := backward (X.jacobian_pos (A i)) (jacobian ν A b X i) (hchild i)
    filter_upwards [hb,ae_all_iff.mpr hh] with x hx hx'
    exact combine (F := fun W ↦ F W b) X x hx hx'

omit [MeasurableSingletonClass L] in
theorem all_lengths
    (h : ∀ X, ∀ᵐ b ∂μ, Split ν p A X b (fun W ↦ F W b)) (X : Frame I r) :
    ∀ᵐ b ∂μ, ∀ᵐ x ∂ν, ∀ n : ℕ, F X b x =
      ∑ w : Word L n, term p A b (fun W ↦ F W b) X w x := by
  filter_upwards [ae_all_iff.mpr (fun n ↦ expansion h n X)] with b hb
  exact ae_all_iff.mpr hb

end AllWords

section Occurrences

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I}
    {ω : ℕ → L} {n : ℕ} {w : Word L n}
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} {b : L → Space I}
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    [MeasurableSpace (Space I)] [BorelSpace (Space I)]

include hρ hl hA in
omit [MeasurableSpace L] [MeasurableSingletonClass L]
    [MeasurableSpace (Space I)] [BorelSpace (Space I)] in
theorem tail_position (X : Frame I r) (h : ω ∈ box w) :
    position A b X ω =
      through A b X w (position A b (follow A X w) (Slices.shifted n ω)) := by
  induction n generalizing X ω with
  | zero =>
    rw [through,follow]
    rfl
  | succ n ih =>
    let τ := fun j ↦ ω (j+1)
    have ht : τ ∈ box (Fin.tail w) := box_shift h
    have hs : Address.prepend (w 0) τ = ω := by
      funext j
      cases j with
      | zero => exact (box_letter h 0).symm
      | succ => rfl
    have hh : Slices.shifted n τ = Slices.shifted (n+1) ω := by
      funext j
      simp only [Slices.shifted,τ,Nat.add_assoc]
    have he := position_step hρ hl hA b (X,0) (w 0) τ
    rw [hs] at he
    refine he.trans ?_
    change localMap A b (X,0) (w 0) (position A b (update A X (w 0)) τ) = _
    rw [ih _ ht,hh,through,follow]
    rfl

end Occurrences

end BranchLaw
end
