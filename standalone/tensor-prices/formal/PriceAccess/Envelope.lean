module

public import PriceAccess.Inputs

/-! The discounted test envelope and the exact one-sided extension. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace OneSided

variable {T : Type*} [CommMonoid T] {S : Model T}

variable {A : Type*} [CommMonoid A] {v : A →* T} {a : A → ℝ}
variable {M : Submonoid T} {w : M → ℝ} {L : M → T → ℝ}

theorem Comparison.envelope (hc : Comparison v a w L)
    (ha : AdditivePrice a) (hs : AtomSupport S M L) (h : ∀ x, UnitExpansion S x) :
    AtomSupport (withInputs S v a) M (best v a L) := by
  have hle (u : M) (x : T) (i : A) :
      test v a L u x i ≤ best v a L u x :=
    le_ciSup (hc.finite hs (h x) u) i
  have hu : a 1 = 0 := by simpa using ha 1 1
  have hbase (u : M) (x : T) : L u x ≤ best v a L u x := by
    simpa only [test,hu,neg_zero,exp_zero,one_mul,map_one] using hle u x 1
  constructor
  · exact fun u x => (hs.nonneg u x).trans (hbase u x)
  · intro u
    refine le_antisymm (ciSup_le fun i => ?_) ((hs.self u).symm.le.trans (hbase u u))
    simpa using hc.refBound u u i
  · intro u x y he
    refine ciSup_le fun i => ?_
    rcases he with e|⟨j,rfl⟩
    · exact (mul_le_mul_of_nonneg_left (hs.mono u (S.step_mul (v i) e))
        (exp_pos _).le).trans (hle u x i)
    · apply le_trans _ (hle u x (i*j))
      unfold test
      rw [← S.scale_mul,hs.scale,← mul_assoc,← exp_add,ha,neg_add,map_mul]
      exact le_of_eq (by rw [mul_assoc (v i),mul_comm (v j) x])
  · intro u r x
    change best v a L u (S.scale r x) = _
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      unfold test
      rw [← S.scale_mul,hs.scale,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hle u x i) (exp_pos _).le
    · rw [mul_comm,← le_div_iff₀ (exp_pos r)]
      refine ciSup_le fun i => ?_
      rw [le_div_iff₀ (exp_pos r),mul_comm]
      apply le_trans _ (hle u (S.scale r x) i)
      unfold test
      rw [← S.scale_mul,hs.scale,mul_left_comm]
  · intro u x y z e
    refine ciSup_le fun i => ?_
    have ht := mul_le_mul_of_nonneg_left (hs.tri u (S.sum_mul (v i) e)) (exp_pos (-a i)).le
    rw [mul_add] at ht
    exact ht.trans (add_le_add (hle u x i) (hle u y i))

theorem Comparison.extend (hc : Comparison v a w L)
    (hw : AdditivePrice w) (ha : AdditivePrice a) (hs : AtomSupport S M L)
    (h : ∀ x, UnitExpansion S x) :
    ∃ f, Price S f ∧ Agrees M w f ∧ ∀ i, f (v i) ≤ a i := by
  have he (x : T) : UnitExpansion (withInputs S v a) x := by
    induction h x with
    | term hx r => exact .term (Or.inl hx) r
    | sum hx _ _ ih ik => exact .sum hx ih ik
  have hbest : AtomComparison w (best v a L) :=
    fun u y => ciSup_le (hc.refBound u y)
  obtain ⟨g,hg,heq⟩ := exists_gauge_of_expansion hw he (hc.envelope ha hs h) hbest
  obtain ⟨f,_,hf,hfw⟩ := hg.extends_price hw heq
  refine ⟨f,⟨⟨hf.unit,hf.sub,fun hx => hf.mono (Or.inl hx),hf.scale,hf.tri⟩,hf.mul⟩,hfw,?_⟩
  intro i
  have e : (withInputs S v a).step 1 ((withInputs S v a).scale (-a i) (1 * v i)) :=
    Or.inr ⟨i,rfl⟩
  have ht := hf.mono e
  rw [hf.scale,one_mul,hf.unit] at ht
  linarith

end OneSided
end PhasePrices
