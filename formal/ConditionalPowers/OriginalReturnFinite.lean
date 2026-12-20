import ConditionalPowers.OriginalReturnClass

/-! A duration bound makes the actual positive return alphabet finite,
including possibly different alphabets on the original arms. -/

noncomputable section
open Set
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords

theorem finite_lists (A : Type) [Finite A] (n : ℕ) :
    {w : List A | w.length ≤ n}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    let T : Set (A × List A) := univ ×ˢ {w : List A | w.length ≤ n}
    have ht : T.Finite := finite_univ.prod ih
    apply ((ht.image (fun p => p.1 :: p.2)).insert []).subset
    rintro (_|⟨a,w⟩) hw
    · exact mem_insert _ _
    · right
      exact ⟨(a,w),⟨mem_univ _,by simpa using hw⟩,rfl⟩

theorem length_lower {A : Type} (d : A → ℝ) {δ : ℝ} (hd : ∀ a, δ ≤ d a)
    (w : List A) : w.length * δ ≤ (w.map d).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,List.map_cons,List.sum_cons]
    linarith [hd a]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F) [Nonempty S.J]

theorem letters_injective : Function.Injective (Block.letters (S := S)) := by
  rintro ⟨w,s,hs,ws⟩ ⟨v,t,ht,vt⟩ e
  change w = v at e
  subst v
  let i := Classical.choice (inferInstance : Nonempty S.J)
  have eq : s = t := (ws i).symm.trans (vt i)
  subst t
  rfl

theorem short_finite (T : ℝ) : {w : Block S | w.time ≤ T}.Finite := by
  let n := ⌈T / S.lo⌉₊
  let K (i : S.J) := {u : List (S.A i) | u.length ≤ n}
  letI : ∀ i, Finite (K i) := fun i => (finite_lists (S.A i) n).to_subtype
  let f : (∀ i, K i) → Words S.A := fun u i => (u i).val
  apply Set.Finite.of_injOn _ (letters_injective S).injOn (finite_range f)
  intro w hw
  have len (i : S.J) : (w.letters i).length ≤ n := by
    have h := (length_lower (S.d i) (S.d_lo i) (w.letters i)).trans
      ((w.sync i).le.trans hw)
    exact_mod_cast ((le_div_iff₀ S.lo_pos).mpr h).trans (Nat.le_ceil _)
  exact ⟨fun i => ⟨w.letters i,len i⟩,rfl⟩

end ConditionalPowers.OriginalReturnClass
