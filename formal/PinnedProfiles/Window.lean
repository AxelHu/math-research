import PinnedProfiles.Binary

/-! Exact indexing of the dyadic angular depths paid by the microscopic covers. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


/-- The spatial root is at depth D₀. The angular side
tⱼ·τ⁻²·2^(om+h) has depth n−D₀+2m−(jb+om+h). -/
structure Window (n D₀ c m J : ℕ) : Prop where
  positive : 0 < m
  margin : 2*m < D₀
  within : D₀ ≤ n
  steps : J = (n-D₀) / width c m

abbrev Index := ℕ × ℕ × ℕ

def indices (J c m : ℕ) : Finset Index := range J ×ˢ (range c ×ˢ range m)

def position (c m : ℕ) (v : Index) : ℕ :=
  v.1 * width c m + (v.2.1*m + v.2.2)

def angle (n D₀ c m : ℕ) (v : Index) : ℕ :=
  (n-D₀ + 2*m) - position c m v

def depths (n D₀ c m J : ℕ) : Finset ℕ :=
  (indices J c m).image (angle n D₀ c m)

variable {n D₀ c m J : ℕ}

theorem index_lt {v : Index} (hv : v ∈ indices J c m) :
    v.1 < J ∧ v.2.1 < c ∧ v.2.2 < m := by
  simpa [indices] using hv

theorem slot_lt {o h : ℕ} (ho : o < c) (hh : h < m) :
    o*m + h < c*m := by
  refine lt_of_lt_of_le (Nat.add_lt_add_left hh _) ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ ho

theorem pos_lt {v : Index} (hv : v ∈ indices J c m) :
    position c m v < J * width c m := by
  obtain ⟨hj,ho,hh⟩ := index_lt hv
  have hw := (slot_lt ho hh).trans_le (Nat.mul_le_mul_right m (Nat.le_add_right c 5))
  exact slot_lt hj hw

theorem two_slots {a b i j k : ℕ} (hi : i < k) (hj : j < k)
    (hh : a*k+i=b*k+j) : a=b ∧ i=j := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim ((slot_lt h hi).not_ge (by omega))
  · subst b
    exact ⟨rfl,Nat.add_left_cancel hh⟩
  · exact False.elim ((slot_lt h hj).not_ge (by omega))

theorem position_injective {v w : Index} (hv : v ∈ indices J c m) (hw : w ∈ indices J c m)
    (he : position c m v = position c m w) : v = w := by
  obtain ⟨_,ho,hh⟩ := index_lt hv
  obtain ⟨_,hp,hk⟩ := index_lt hw
  have hb : c*m ≤ width c m := Nat.mul_le_mul_right m (Nat.le_add_right c 5)
  obtain ⟨h₁,h₂⟩ := two_slots ((slot_lt ho hh).trans_le hb) ((slot_lt hp hk).trans_le hb) he
  obtain ⟨h₃,h₄⟩ := two_slots hh hk h₂
  exact Prod.ext h₁ (Prod.ext h₃ h₄)

namespace Window

variable (W : Window n D₀ c m J)
include W

theorem covers_time : J * width c m ≤ n - D₀ := by
  rw [W.steps]
  exact Nat.div_mul_le_self _ _

theorem angle_lt {v : Index} (_hv : v ∈ indices J c m) : angle n D₀ c m v < n := by
  unfold angle
  have h := W.margin
  have hn := W.within
  omega

theorem exact_position {v : Index} (hv : v ∈ indices J c m) :
    angle n D₀ c m v + position c m v = n-D₀ + 2*m := by
  have h := (pos_lt hv).trans_le W.covers_time
  exact Nat.sub_add_cancel (by omega)

omit W in
theorem angle_inside {v : Index} (hv : v ∈ indices J c m) :
    n-D₀+4*m - (v.1+1)*width c m ≤ angle n D₀ c m v ∧
      angle n D₀ c m v ≤ n-D₀+4*m - v.1 * width c m := by
  obtain ⟨_,ho,hh⟩ := index_lt hv
  have h : v.2.1*m + v.2.2 + 2*m ≤ width c m := by
    have := slot_lt ho hh
    rw [width,add_mul]
    omega
  unfold angle position
  rw [Nat.succ_mul v.1 (width c m)]
  omega

theorem angle_injective : Set.InjOn (angle n D₀ c m) ↑(indices J c m) := by
  intro v hv w hw he
  apply position_injective hv hw
  have h₁ := (pos_lt hv).trans_le W.covers_time
  have h₂ := (pos_lt hw).trans_le W.covers_time
  unfold angle at he
  omega

theorem subset : depths n D₀ c m J ⊆ range n := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (W.angle_lt hv)

theorem cardinal : (depths n D₀ c m J).card = J * (c*m) := by
  rw [depths,card_image_iff.mpr W.angle_injective]
  simp [indices]

theorem omitted : ((range n) \ depths n D₀ c m J).card ≤ D₀ + 5*m*J + width c m := by
  rw [card_sdiff_of_subset W.subset,card_range,W.cardinal]
  have hp : 0 < width c m := Nat.mul_pos (by omega) W.positive
  have hr := Nat.mod_lt (n-D₀) hp
  have hh := Nat.mod_add_div (n-D₀) (width c m)
  rw [← W.steps, mul_comm (width c m) J,
    show J * width c m = J*(c*m) + 5*m*J by unfold width;ring] at hh
  omega

end Window

end PinnedProfiles
