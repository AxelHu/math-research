module
public import CommutingLifts.DoublePassShear

/-!
# Presentation of the ordered quotient by a single alternating obstruction map
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Board

theorem plane_left (i : ℕ) (u w : V) :
    A.plane (0,(A.x^i) u,0,(A.x^i) w) =
    (A.step.x^(i+1)) (A.p (u + A.y w) 0 w 0) := by
  rw [A.plane_eq, A.step_xpow, pow_succ' A.x]
  simp only [map_zero, add_zero, zero_add, mul_apply_eq_comp, map_add,
    commuteAt (A.xy.symm.pow_right i)]

theorem plane_right (j : ℕ) (u w : V) :
    A.plane (0,0,(A.y^j) u,(A.y^j) w) =
    (A.step.y^(j+1)) (A.p (u + A.x w) w 0 0) := by
  rw [A.plane_eq, A.step_ypow, pow_succ' A.y]
  simp only [map_zero, add_zero, zero_add, mul_apply_eq_comp, map_add,
    commuteAt (A.xy.pow_right j), commuteAt A.xy]

theorem power_eq (i j : ℕ) :
    (ker (A.packet i j)).map A.plane = A.step.box (i+1) (j+1) := by
  ext z
  rw [Submodule.mem_map, A.step.box_iff]
  constructor
  · rintro ⟨⟨a,b,c,d⟩, hu,rfl⟩
    rw [mem_ker, A.packet_zero, A.box_iff] at hu
    obtain ⟨rfl,⟨b,rfl⟩,⟨c,rfl⟩,w,t,rfl⟩ := hu
    refine ⟨A.p (b + A.y w) 0 w 0, A.p (c + A.x t) t 0 0, ?_⟩
    rw [← A.plane_left, ← A.plane_right, ← map_add]
    simp
  · rintro ⟨u,v,rfl⟩
    obtain ⟨a,_,w,_,rfl⟩ := A.p_surj u
    obtain ⟨b,t,_,_,rfl⟩ := A.p_surj v
    refine ⟨(0,(A.x^i) (a-A.y w),0,(A.x^i) w) + (0,0,(A.y^j) (b-A.x t),(A.y^j) t),
      (ker _).add_mem ?_ ?_, ?_⟩
    · rw [mem_ker, A.packet_zero]
      exact ⟨rfl,⟨_,rfl⟩,zero_mem _, Submodule.mem_sup_left ⟨_,rfl⟩⟩
    · rw [mem_ker, A.packet_zero]
      exact ⟨rfl,zero_mem _,⟨_,rfl⟩, Submodule.mem_sup_right ⟨_,rfl⟩⟩
    · rw [map_add, A.plane_left, A.plane_right, sub_add_cancel, sub_add_cancel]
      simp only [A.step_xpow, A.step_ypow]

theorem null_packet {i j : ℕ} (hi : i ≤ R) (hj : j ≤ R) {q : Four V}
    (h : A.plane q = 0) (hd : q.2.2.2 ∈ A.box R R) : A.packet i j q = 0 := by
  obtain ⟨a,b,c,d⟩ := q
  change d ∈ A.box R R at hd
  rw [A.plane_eq, A.p_zero] at h
  have hb : b ∈ range (A.x^R) := by
    simpa using (range (A.x^R)).sub_mem h.2.1 (A.y_box hd)
  have hc : c ∈ range (A.y^R) := by
    simpa using (range (A.y^R)).sub_mem h.2.2.1 (A.x_box hd)
  apply (A.packet_zero ..).mpr
  exact ⟨by simpa [A.x_kill hb,A.y_kill hc,A.x_kill (A.y_box hd)] using h.1,
    imLower hi hb, imLower hj hc, A.box_le hi hj hd⟩

theorem plane_null {i j : ℕ} (hi : i ≤ R) (hj : j ≤ R) {q : Four V}
    (h : A.plane q = 0) : A.packet i j q ∈ A.neg.map ((A.packet i j).comp A.loss) := by
  have hd : q.2.2.2 ∈ A.lose := by
    obtain ⟨a,b,c,d⟩ := q
    rw [A.plane_eq, A.p_zero] at h
    exact h.2.2.2
  obtain ⟨z,hz,k,hk,he⟩ := Submodule.mem_sup.mp hd
  have ht : A.plane (q - A.loss z) = 0 := by
    rw [map_sub, h, A.plane_loss, (A.p_zero ..).mpr ⟨rfl,zero_mem _,zero_mem _,
      A.negLose hz⟩, sub_zero]
  have heq : (q - A.loss z).2.2.2 ∈ A.box R R := by
    change q.2.2.2-z ∈ _
    rw [← he, add_sub_cancel_left]
    exact hk
  have he' := A.null_packet hi hj ht heq
  rw [map_sub, sub_eq_zero] at he'
  exact ⟨z,hz,he'.symm⟩

theorem packet_criterion {i j : ℕ} (hi : i ≤ R) (hj : j ≤ R) (q : Four V) :
    A.plane q ∈ A.step.box (i+1) (j+1) ↔
      A.packet i j q ∈ A.neg.map ((A.packet i j).comp A.loss) := by
  rw [← A.power_eq, Submodule.mem_map]
  constructor
  · rintro ⟨p,hp,he⟩
    have hi' := A.plane_null hi hj (q := q-p) (by rw [map_sub, he, sub_self])
    rwa [map_sub, mem_ker.mp hp, sub_zero] at hi'
  · rintro ⟨z,hz,he⟩
    refine ⟨q-A.loss z, mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact he.symm), ?_⟩
    rw [map_sub, A.plane_loss, (A.p_zero ..).mpr ⟨rfl, zero_mem _, zero_mem _,
      A.negLose hz⟩, sub_zero]

end Board

end DoublePass

end
end CommutingLifts
