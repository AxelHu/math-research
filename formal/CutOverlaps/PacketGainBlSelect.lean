import CutOverlaps.PacketGainBlRead

/-! Each pair uses only one family of exceptional zeros.
A pair above the resolution threshold uses the smaller exponent
for a lower bound. A pair below it only needs stability if
the test can see a mesh crossing. -/

noncomputable section
open Set Metric CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Localization
open Components Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {r ε : ℝ} {k : ℕ}

open Extend Phase
variable {v j l : ℕ} {a b : ℝ} {C : Charts r}

structure Rates (C : Charts r) (v j k l : ℕ) (a b : ℝ) : Prop where
  small : period v ≤ r/2
  order : k ≤ l
  test : 4 < (2:ℝ)^l * a
  price : 4 ≤ (2:ℝ)^k * b
  room : 2^C.steps*k*(5+v) ≤ j

structure Pair (u w H : Piece G) (j : ℕ) (a b : ℝ) : Prop where
  resolve : gap u w (H.act 0) ≤ period j → ∀ t, gap u w t ≤ b
  read : a ≤ gap u w (H.act 0) →
    Probe.Localized (u.join H).wordFun (w.join H).wordFun 1

theorem Short.mono {H : Piece G} (s : Short H l ε) (le : k ≤ l) : Short H k ε := by
  refine ⟨s.span,le_trans ?_ s.speed⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)) (tolerance_pos _).le

def Checks (C : Charts r) (u w : Piece G) (v j l : ℕ) (a b : ℝ) :=
  ∃ S : Finset ℝ, S.card ≤ C.centers.card * (2^C.steps*l) ∧
    ∀ H : Piece G, Short H (2^C.steps*l) (period v) →
      Outside S (period v) (H.act 0) → Pair u w H j a b

theorem select (E : Extend G r) (h : Rates C v j k l a b) (u w : Piece G) :
    Checks C u w v j l a b := by
  obtain ⟨f,hf,eq⟩ := E.difference u w
  have small : period v ≤ r := by linarith only [h.small,C.pos]
  by_cases far : ∃ x, b < gap u w x
  · obtain ⟨x,hx⟩ := far
    have anchor := h.price.trans_lt (mul_lt_mul_of_pos_left hx (by positivity))
    obtain ⟨S,size,good⟩ := C.project hf eq (by norm_num) (period_pos _) h.small x anchor
    have le : 2^C.steps*k ≤ 2^C.steps*l := Nat.mul_le_mul_left _ h.order
    refine ⟨S,size.trans (Nat.mul_le_mul_left _ le),?_⟩
    intro H short outside
    have win := good _ outside
    exact ⟨fun near => (not_le_of_gt (win.separate E.pos E.small h.room) near).elim,
      fun _ => win.read (period_pos _) small (short.mono le)⟩
  push Not at far
  by_cases test : ∃ x, a ≤ gap u w x
  · obtain ⟨x,hx⟩ := test
    have anchor := h.test.trans_le (mul_le_mul_of_nonneg_left hx (by positivity))
    obtain ⟨S,size,good⟩ := C.project hf eq (by norm_num) (period_pos _) h.small x anchor
    exact ⟨S,size,fun _ short outside =>
      ⟨fun _ => far,fun _ => (good _ outside).read (period_pos _) small short⟩⟩
  exact ⟨∅,by simp,fun H _ _ => ⟨fun _ => far,fun hit => (test ⟨H.act 0,hit⟩).elim⟩⟩

end DistinctPressure.PacketGain.Localization
