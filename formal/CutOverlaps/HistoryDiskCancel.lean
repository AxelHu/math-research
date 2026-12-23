import CutOverlaps.HistoryDiskSuffix

/-! The common suffix after a short dilation can be arbitrarily
long. Its length enters only into the original report precision. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

namespace Ground
variable (p : Ground F K D I V i q)
include p


theorem anchor (m : ℕ) (hz : z ∈ Ω) :
    RealMultipliers.word φ (List.replicate m i) z = q^m*z := by
  induction m with
  | zero => simp [RealMultipliers.word]
  | succ m ih =>
    rw [List.replicate_succ,RealMultipliers.word,Function.comp_apply,
      p.base.rule _ (F.maps _ hz),ih,pow_succ',mul_assoc]

theorem cancel {k : ℕ → ℕ} (growth : ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, m ≤ b*k m)
    (H E : ℕ) :
    ∃ T : ℕ, ∀ᶠ m : ℕ in atTop, ∀ N ≥ m, ∀ w v S : List A,
      let a := List.replicate (k m) i
      (v ++ (a ++ S)).length ≤ H*N →
      Close φ I (w ++ (a ++ S)) (v ++ (a ++ S)) (period (T*N)) →
      Close φ I (w ++ a) (v ++ a) (period (E*m) * pairSize φ w v) := by
  obtain ⟨B,amplify⟩ := p.amplify H
  have c := zero_lt_one.trans_le p.one
  have nn : 0 ≤ 1 + 4*p.data.maximum^2*p.C := by positivity
  have fast := Cylinder.fast growth p.base.pos.le p.base.small
  obtain ⟨L,event⟩ := transfer fast p.pos nn (by positivity : 0 ≤ 2*p.C) B E
  have tend := ((tendsto_pow_atTop_nhds_zero_of_lt_one p.base.pos.le p.base.small).comp
    (Cylinder.grows growth)).const_mul (2*p.C)
  rw [mul_zero] at tend
  refine ⟨L+p.P*H,?_⟩
  filter_upwards [eventually_gt_atTop 0,event,tend.eventually (gt_mem_nhds p.pos)]
    with m pos test short
  intro N high w v S a len small z hz
  obtain ⟨tiny,big⟩ := amplify N (pos.trans_le high) w v (a ++ S) len L small
  let F₀ := RealMultipliers.word φ a
  let x := RealMultipliers.word φ S 0
  have hx := p.stays S p.origin
  have h : dist (F₀ z) (RealMultipliers.word φ (a ++ S) 0) ≤
      2*p.C*‖q‖^(k m) := by
    rw [word_append,Function.comp_apply]
    change dist (RealMultipliers.word φ a z) (RealMultipliers.word φ a x) ≤ _
    rw [p.anchor (k m) (p.base.base hz),p.anchor (k m) (p.base.base hx),dist_eq_norm,
      ←mul_sub,norm_mul,norm_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le z x).trans ((add_le_add (p.boundI hz) (p.boundI hx)).trans_eq
        (two_mul p.C).symm)) (by positivity)
  have lt := h.trans_lt short
  have out := test N high _ _ _ big tiny (mem_ball.mpr lt) (lt.le.trans p.unit) h
  rw [word_append,word_append,Function.comp_apply,Function.comp_apply]
  exact (read_diff (p.size_pos w v)).mp out


end Ground

end CutOverlaps.History.Disks
