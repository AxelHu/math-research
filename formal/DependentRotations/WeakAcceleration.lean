import DependentRotations.WeakExponentNet

/-!
# From one initial net to the full equal-count approximation theorem
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter

variable {K α : Type*} [Group K] [DecidableEq α] {H : Subgroup K}
  {v : α → K} {d : K → K → ℝ} {b m q : ℕ} {A L η B x : ℝ}

theorem InitialNet.series (hi : InitialNet H v d b m (netTolerance L 0))
    (hd : BracketDistance d) (hc : LocalBrackets H d q A η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hη : netTolerance L 0 ≤ η)
    (hC : A+q*(4*A+2) < Real.exp L) (n : ℕ) :
    InitialNet H v d b ((4*q+1)^n*m) (netTolerance L n) := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact ih.correct hd hc hA (netTolerance_pos _ _) (netTolerance_le_one hL _)
      ((netTolerance_mono _).trans hη) (netTolerance_gain hC _)

theorem InitialNet.at_precision (hi : InitialNet H v d b m (netTolerance L 0))
    (hd : BracketDistance d) (hc : LocalBrackets H d q A η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hη : netTolerance L 0 ≤ η)
    (hC : A+q*(4*A+2) < Real.exp L)
    (hB : 0 < B) (hx : 0 < x) (hl : 1/B ≤ Real.log x) :
    ∃ M : ℕ, (M:ℝ) ≤ ((3/2*B)^netExponent q * m) * (Real.log x)^netExponent q ∧
      InitialNet H v d b M (x^(-B)) := by
  obtain ⟨n,herr,hlen⟩ := netCost q m hL hB hx hl
  refine ⟨_,hlen,fun g => ?_⟩
  obtain ⟨y,hy,hp⟩ := hi.series hd hc hA hL hη hC n g
  exact ⟨y,hy.trans_le herr,hp⟩

theorem InitialNet.equalCount (hi : InitialNet H v d b m (netTolerance L 0))
    (hd : BracketDistance d) (hc : LocalBrackets H d q A η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hη : netTolerance L 0 ≤ η)
    (hC : A+q*(4*A+2) < Real.exp L) :
    EqualCountNets H.subtype (fun g h : H => d g h) v b := by
  intro B hB
  refine ⟨netExponent q,(3/2*B)^netExponent q * m,?_⟩
  have ht : Tendsto (fun j : ℕ => Real.log (j:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/B)),eventually_gt_atTop 0] with j hj hj'
  obtain ⟨M,hM,hn⟩ := hi.at_precision hd hc hA hL hη hC hB (Nat.cast_pos.mpr hj') hj
  exact ⟨M,hM,hn.explicit⟩

theorem LocalBrackets.equalCount (hc : LocalBrackets H d q A η) (hd : BracketDistance d)
    (hA : 0 ≤ A) (hη : 0 < η)
    (hi : ∀ ε : ℝ, 0 < ε → ∃ r m : ℕ, 0 < r ∧ ∀ b ≥ r, InitialNet H v d b m ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets H.subtype (fun g h : H => d g h) v b := by
  obtain ⟨L,hL,hC,hη'⟩ := netTolerance_start (A+q*(4*A+2)) hη
  obtain ⟨r,m,hr,hn⟩ := hi _ (netTolerance_pos L 0)
  exact ⟨r,hr,fun b hb => (hn b hb).equalCount hd hc hA hL hη' hC⟩

end DependentRotations.Mixing
