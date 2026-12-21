import PinnedFourier.RecordsPrune

/-! Unit tags and rounded normal records can both be taken from an
explicit finite covering. Count one choice per coarse level. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

def vecCode (δ : ℝ) (x : Vec) : Four → ℤ := fun i => ⌊x i / δ⌋

def codeGrid (δ : ℝ) : Finset (Four → ℤ) :=
  let N := ⌈1/δ⌉₊
  Fintype.piFinset fun _ : Four => Icc ((0 : ℤ) - N) (0 + ↑N)

def netBound (δ : ℝ) : ℝ := (2 * (⌈1 / δ⌉₊ : ℝ) + 1)^4

theorem codeGrid_size (δ : ℝ) : ((codeGrid δ).card : ℝ) ≤ netBound δ := by
  unfold codeGrid netBound
  apply pi_size
  intro i
  exact (int_interval_size (0 : ℤ) ⌈1 / δ⌉₊).le

theorem vecCode_mem {δ : ℝ} (hd : 0 < δ) {x : Vec} (hx : IsUnitVec x) :
    vecCode δ x ∈ codeGrid δ := by
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
  have hceil := (div_le_div_of_nonneg_right (hx.bound i) hd.le).trans (Nat.le_ceil (1 / δ))
  have hb : |x i / δ| ≤ (⌈1 / δ⌉₊ : ℝ) := by simpa [abs_div,abs_of_pos hd] using hceil
  obtain ⟨h₀,h₁⟩ := abs_le.mp hb
  have hl : -(⌈1 / δ⌉₊ : ℤ) ≤ ⌊x i / δ⌋ := Int.le_floor.mpr (by simpa using h₀)
  have hh : ⌊x i / δ⌋ ≤ (⌈1 / δ⌉₊ : ℤ) := by
    exact_mod_cast (Int.floor_le _).trans h₁
  simpa [vecCode] using And.intro hl hh

theorem close_of_code {δ : ℝ} (hd : 0 < δ) {x y : Vec}
    (he : vecCode δ x = vecCode δ y) (i : Four) : |x i - y i| ≤ δ := by
  have h : ⌊x i / δ + 0⌋ = ⌊y i / δ + 0⌋ := by simpa [vecCode] using congrFun he i
  have h₁ := floor_diff h
  rw [← sub_div, abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul] at h₁
  exact h₁

structure SphereCover (δ : ℝ) (D : Finset Vec) : Prop where
  size : (D.card : ℝ) ≤ netBound δ
  unit : ∀ v ∈ D, IsUnitVec v
  approx : ∀ x, IsUnitVec x → ∃ v ∈ D, ∀ i, |x i - v i| ≤ δ

theorem sphere_cover {δ : ℝ} (hd : 0 < δ) : ∃ D, SphereCover δ D := by
  classical
  let ok := fun c : Four → ℤ => ∃ v : Vec, IsUnitVec v ∧ vecCode δ v = c
  let C := (codeGrid δ).filter ok
  let pick := fun c => if hc : ok c then hc.choose else (0 : Vec)
  have hs : ∀ c ∈ C, IsUnitVec (pick c) ∧ vecCode δ (pick c) = c := by
    intro c hc
    have ho : ok c := (mem_filter.mp hc).2
    simp only [pick,dif_pos ho]
    exact ho.choose_spec
  refine ⟨C.image pick,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr (card_image_le.trans (card_filter_le _ _))).trans (codeGrid_size δ)
  · intro v hv
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    exact (hs c hc).1
  · intro x hx
    have hc : vecCode δ x ∈ C := mem_filter.mpr ⟨vecCode_mem hd hx,x,hx,rfl⟩
    exact ⟨_,mem_image_of_mem pick hc,close_of_code hd (hs _ hc).2.symm⟩

theorem netBound_le {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    netBound δ ≤ (5 / δ)^4 := by
  apply pow_le_pow_left₀ (by positivity)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 1 / δ by positivity)
  have h : 2 * (1 / δ + 1) + 1 ≤ 5 / δ := by
    field_simp
    linarith
  linarith

theorem SphereCover.record_count {δ : ℝ} {D : Finset Vec} (h : SphereCover δ D)
    {n : ℕ} {S : Finset (Fin n → Vec)} (hs : ∀ f ∈ S, ∀ i, f i ∈ D) :
    (S.card : ℝ) ≤ netBound δ ^ n := by
  have hsub : S ⊆ Fintype.piFinset (fun _ : Fin n => D) :=
    fun f hf => Fintype.mem_piFinset.mpr (hs f hf)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (pi_size (s := fun _ : Fin n => D) fun _ => h.size)

end PinnedFourier.Records
