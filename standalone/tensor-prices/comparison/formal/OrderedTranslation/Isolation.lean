module

public import OrderedTranslation.Saturation

@[expose] public section

/-!
# Detecting isolated values by a string of differences

For a direction v with nonzero value only at the initial point of
an orbit segment, the repeated difference of the maximal order is
still nonzero there. The argument uses just cancellation, and works
after mapping to an arbitrary group.
-/

namespace OrderedPhases.Calculus

variable {D G H : Type*} [AddCommGroup D] [Group G] [Group H]
  {f : D → G} {v z : D} {m : ℕ} {q : G →* H}

theorem walk_append (js ks : List D) (f : D → G) :
    walk (addStep _) (js ++ ks) f =
    walk (addStep _) ks (walk (addStep _) js f) := by
  induction js generalizing f with
  | nil => rfl
  | cons j js ih => exact ih _

theorem isolated (hn : q (f z) ≠ 1)
    (hz : ∀ i : ℕ, 0 < i → i ≤ m → q (f (i • v + z)) = 1) :
    q (walk (addStep _) (List.replicate m v) f z) ≠ 1 := by
  induction m generalizing f with
  | zero => exact hn
  | succ m ih =>
    rw [List.replicate_succ,walk]
    apply ih
    · change q (f (v+z) * (f z)⁻¹) ≠ 1
      have he := hz 1 (by omega) (by omega)
      rw [one_smul] at he
      rw [map_mul,map_inv,he,one_mul,Ne,inv_eq_one]
      exact hn
    intro i hi him
    change q (f (v+(i • v+z)) * (f (i • v+z))⁻¹) = 1
    rw [map_mul,map_inv,← add_assoc,add_comm v,← succ_nsmul,
      hz (i+1) (by omega) (by omega),hz i hi (by omega),inv_one,one_mul]

theorem walk_vanishes {P : D → Prop} (hz : ∀ z, P z → q (f z) = 1)
    (hs : ∀ z, P z → P (v + z)) (m : ℕ) :
    ∀ z, P z → q (walk (addStep _) (List.replicate m v) f z) = 1 := by
  induction m generalizing f with
  | zero => exact hz
  | succ m ih =>
    rw [List.replicate_succ,walk]
    apply ih
    intro z h
    change q (f (v+z) * (f z)⁻¹) = 1
    rw [map_mul,map_inv,hz _ h,hz _ (hs _ h),inv_one,one_mul]

end OrderedPhases.Calculus

namespace OrderedPhases.Translation

open Calculus

variable {X I : Type*} [AddGroup X] {p r : ℕ} [Fact p.Prime]
  {F : Functions X p} {x₀ : X} {x : I → X} {a : Dual X p}

/-- Biorthogonality is the only independence assumption. -/
structure Frame (x₀ : X) (x : I → X) (a : Dual X p) (v : I → Dual X p) : Prop where
  origin : a x₀ = 1
  kernel : ∀ i, a (x i) = 0
  fixed : ∀ i, v i x₀ = 0
  diagonal : ∀ i, v i (x i) = 1
  off : ∀ i j, i ≠ j → v i (x j) = 0

variable {v : I → Dual X p}

theorem direction_differences (fr : Frame x₀ x a v) (hn : trunc _ (r+1) (F a) ≠ 1)
    (hz : ∀ ℓ : Dual X p, ℓ x₀ = 0 ∨ (∃ i, ℓ (x i) ≠ 0) →
      trunc _ (r+1) (F ℓ) = 1) (T : Finset I) :
    ∃ js, List.length js = T.card * (p-1) ∧
      trunc _ (r+1) (walk (addStep _) js F a) ≠ 1 ∧
      ∀ ℓ : Dual X p, ℓ x₀ = 0 ∨ (∃ i ∉ T, ℓ (x i) ≠ 0) →
        trunc _ (r+1) (walk (addStep _) js F ℓ) = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨[],by simp,hn,fun ℓ h => hz ℓ (by simpa using h)⟩
  | @insert i T hi ih =>
    obtain ⟨js,hl,hne,ht⟩ := ih
    refine ⟨js ++ List.replicate (p-1) (v i),?_,?_,?_⟩
    · rw [List.length_append,List.length_replicate,hl,Finset.card_insert_of_notMem hi,
        add_mul,one_mul]
    · rw [walk_append]
      apply isolated hne
      intro j hj hjp
      apply ht
      right
      refine ⟨i,hi,?_⟩
      have he : (j : ZMod p) ≠ 0 := by
        intro h
        have := Nat.le_of_dvd hj ((ZMod.natCast_eq_zero_iff j p).mp h)
        omega
      simp [fr.kernel,fr.diagonal,nsmul_eq_mul,he]
    rw [walk_append]
    apply walk_vanishes
    · intro ℓ h
      apply ht
      rcases h with h|⟨j,hj,hz⟩
      · exact Or.inl h
      exact Or.inr ⟨j,fun h => hj (Finset.mem_insert_of_mem h),hz⟩
    intro ℓ h
    rcases h with h|⟨j,hj,hz⟩
    · exact Or.inl (by simp [fr.fixed,h])
    have hij : i ≠ j := by
      rintro rfl
      exact hj (Finset.mem_insert_self _ _)
    exact Or.inr ⟨j,hj,by simp [fr.off i j hij,hz]⟩

theorem isolation_bound [Fintype I] (fr : Frame x₀ x a v) (hn : trunc _ (r+1) (F a) ≠ 1)
    (hz : ∀ ℓ : Dual X p, ℓ x₀ = 0 ∨ (∃ i, ℓ (x i) ≠ 0) →
      trunc _ (r+1) (F ℓ) = 1) (hb : Bound r 0 F) :
    Fintype.card I * (p-1) < r+1 := by
  obtain ⟨js,hl,he,ht⟩ := direction_differences fr hn hz Finset.univ
  rw [Finset.card_univ] at hl
  by_contra! h
  have hd := hb (js ++ [a]) (by rw [List.length_append]; simp; omega) 0
  have hz₀ := ht 0 (Or.inl rfl)
  rw [walk_append,walk,walk,← trunc_one] at hd
  let g := walk (addStep _) js F
  change trunc _ (r+1) (g (a+0) * (g 0)⁻¹) = 1 at hd
  rw [map_mul,map_inv,add_zero,hz₀,inv_one,mul_one] at hd
  exact he hd

end OrderedPhases.Translation
