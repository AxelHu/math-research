import PhaseDetection.MDSPolar

/-!
# Detection at one prescribed anchor

Fix one partition with anchor j. It suffices to compare it with the
partitions obtained by one exchange between its two parts. The proof
subtracts a column form to kill the two central axes. Each exchange
then measures an entry of the remaining bilinear form.
-/

namespace PhaseDetection.MDS

open Finset
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ} {j : J}

/-- A coordinate axis, without normalization. -/
def Axis (L : J → V →ₗ[F] F) (S : Finset J) (i : J) (x : V) : Prop :=
  ∀ k ∈ S, k ≠ i → L k x = 0

/-- One of the (d-1)^2 exchanges between the two parts of a frame. -/
def Frame.Exchange (P R : Frame L d j) : Prop :=
  ∃ i ∈ P.U, ∃ k, k ≠ j ∧ k ∉ P.U ∧ R.U = insert k (P.U.erase i)

variable [Fintype J]

theorem Full.on_axis (h : Full L d) {S : Finset J} (hs : S.card = d)
    {i : J} (_hi : i ∈ S) {a : V} (ha : Axis L S i a) (hne : L i a ≠ 0)
    {x : V} (hx : Axis L S i x) : ∃ t : F, x = t • a := by
  let t := L i x / L i a
  refine ⟨t, (h.project S hs).1 ?_⟩
  funext k
  change L k.val x = L k.val (t • a)
  rw [map_smul, smul_eq_mul]
  by_cases he : k.val = i
  · rw [he]
    exact (div_mul_cancel₀ _ hne).symm
  · rw [ha k.val k.property he, hx k.val k.property he, mul_zero]

/-- The coefficient that cancels a fixed linear functional on one axis. -/
theorem Full.axis_factor (h : Full L d) {S : Finset J} (hs : S.card = d)
    {i : J} (hi : i ∈ S) (f : V →ₗ[F] F) {b : V} (hb : L i b ≠ 0) :
    ∃ c : F, ∀ x, Axis L S i x → f x = c * (L i x * L i b) := by
  obtain ⟨a, ha, hz⟩ := h.unit ((card_erase_add_one hi).trans hs) (notMem_erase i S)
  have axis : Axis L S i a := fun k hk hne => hz k (mem_erase.mpr ⟨hne, hk⟩)
  refine ⟨f a / L i b, fun x hx => ?_⟩
  obtain ⟨t, rfl⟩ := h.on_axis hs hi axis (by rw [ha]; exact one_ne_zero) hx
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, mul_one, mul_left_comm,
    div_mul_cancel₀ _ hb]

namespace Frame

omit [Fintype J] in
theorem size_left (P : Frame L d j) : (insert j P.U).card = d := by
  rw [card_insert_of_notMem P.miss, P.size]

theorem size_right (P : Frame L d j) (h : Full L d) : P.Uᶜ.card = d := by
  have ht := h.size
  have hu := P.size
  rw [card_compl]
  omega

omit [Fintype J] in
theorem axis_a (P : Frame L d j) : Axis L (insert j P.U) j P.a :=
  fun k hk hn => P.za k ((mem_insert.mp hk).resolve_left hn)

theorem axis_b (P : Frame L d j) : Axis L P.Uᶜ j P.b :=
  fun k hk hn => P.zb k hn (mem_compl.mp hk)

/-- Both central restrictions can be matched by one column form. At the
anchor the two prescriptions agree, since they use the same pair. -/
theorem centered (P : Frame L d j) (h : Full L d) (B : V →ₗ[F] V →ₗ[F] F) :
    ∃ c : J → F, (∀ x, B x P.b = columnForm L c x P.b) ∧
      ∀ y, B P.a y = columnForm L c P.a y := by
  let S := insert j P.U
  let T := P.Uᶜ
  have hS := P.size_left
  have hT := P.size_right h
  have on_coord (i : J) : ∃ u : F,
      (i ∈ S → ∀ x, Axis L S i x → B x P.b = u * (L i x * L i P.b)) ∧
      (i ∈ T → ∀ y, Axis L T i y → B P.a y = u * (L i P.a * L i y)) := by
    by_cases hij : i = j
    · subst i
      refine ⟨B P.a P.b, fun hi x hx => ?_, fun hi y hy => ?_⟩
      · obtain ⟨t, rfl⟩ := h.on_axis hS hi P.axis_a (by rw [P.ua]; exact one_ne_zero) hx
        rw [map_smul B, LinearMap.smul_apply, map_smul, P.ua, P.ub, smul_eq_mul, smul_eq_mul,
          mul_one, mul_one, mul_comm]
      · obtain ⟨t, rfl⟩ := h.on_axis hT hi P.axis_b (by rw [P.ub]; exact one_ne_zero) hy
        rw [map_smul, map_smul, P.ua, P.ub, smul_eq_mul, smul_eq_mul, mul_one, one_mul,
          mul_comm]
    by_cases hi : i ∈ P.U
    · obtain ⟨u, hu⟩ := h.axis_factor hS (mem_insert_of_mem hi) (B.flip P.b) (P.ne_b h hi)
      exact ⟨u, fun _ => hu, fun ht => (mem_compl.mp ht hi).elim⟩
    · obtain ⟨u, hu⟩ := h.axis_factor hT (mem_compl.mpr hi) (B P.a) (P.ne_a h hi)
      refine ⟨u, fun hs => (hi ((mem_insert.mp hs).resolve_left hij)).elim, ?_⟩
      intro _ y hy
      rw [hu y hy, mul_comm (L i y)]
  choose c hc using on_coord
  refine ⟨c, fun x => ?_, fun y => ?_⟩
  · apply sub_eq_zero.mp
    apply h.linear_zero S hS ((B - columnForm L c).flip P.b) _ x
    intro i hi u hu
    change B u P.b - columnForm L c u P.b = 0
    rw [sub_eq_zero, (hc i).1 hi u hu, columnForm_apply, sum_eq_single i]
    · intro k _ hne
      by_cases hk : k ∈ S
      · rw [hu k hk hne, zero_mul, mul_zero]
      · simp only [S, mem_insert, not_or] at hk
        rw [P.zb k hk.1 hk.2, mul_zero, mul_zero]
    · simp
  · apply sub_eq_zero.mp
    apply h.linear_zero T hT ((B - columnForm L c) P.a) _ y
    intro i hi v hv
    change B P.a v - columnForm L c P.a v = 0
    rw [sub_eq_zero, (hc i).2 hi v hv, columnForm_apply, sum_eq_single i]
    · intro k _ hne
      by_cases hk : k ∈ P.U
      · rw [P.za k hk, zero_mul, mul_zero]
      · rw [hv k (mem_compl.mpr hk) hne, mul_zero, mul_zero]
    · simp

end Frame
end PhaseDetection.MDS
