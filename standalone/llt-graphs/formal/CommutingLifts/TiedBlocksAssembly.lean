module
public import CommutingLifts.TiedBlocksMeasure

/-!
# Joint image, single image and alternating gain of the two coupled tests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TiedBlocks

open scoped Classical

open Module LinearMap
open DoublePass

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Pair

theorem all_corners (h : A.I) (hp : Pure A) {b s : ℕ} (hb : b ≤ R+1) (hs : 0 < s) (a : ℕ) :
    (ker (bands A b s)).map (remnant A s a b) = range (theta A a b) := by
  ext q
  constructor
  · rintro ⟨⟨m,z⟩,u,rfl⟩
    obtain ⟨f,w,hw⟩ := normal A h hp hb s (mem_ker.mp u)
    exact ⟨w,(remainder A hs a m z f w hw).symm⟩
  · rintro ⟨w,rfl⟩
    refine ⟨-(0,(v (K := K)^s) w), ?_,?_⟩
    · apply mem_ker.mpr
      rw [map_neg,shift_bands A h hp hb,neg_zero]
    · rw [map_neg,remnant_def]
      change -(A.box a b).mkQ (0 - _) = _
      rw [zero_sub,map_neg,neg_neg,shifted]

theorem only_corners (h : A.I) (hp : Pure A) {b s : ℕ} (he : b+s = R+1)
    (hs : 0 < s) (a : ℕ) :
    (ker ((bands A b s).comp (LinearMap.inl K _ _))).map
      ((remnant A s a b).comp (LinearMap.inl K _ _)) = (ker (eta A)).map (theta A a b) := by
  have hb : b ≤ R+1 := by omega
  ext q
  constructor
  · rintro ⟨m,u,rfl⟩
    change bands A b s (m,0) = 0 at u
    obtain ⟨f,w,hw⟩ := normal A h hp hb s u
    refine ⟨w,mem_ker.mpr ((kernel_old A he w).mp ⟨m - (v (K := K)^s) f,?_⟩), (remainder A hs a m 0 f w hw).symm⟩
    rw [zero_add] at hw
    exact hw
  · rintro ⟨w,u,rfl⟩
    obtain ⟨m,hm⟩ := (kernel_old A he w).mpr (mem_ker.mp u)
    have hb' := exact_bands A h hp hb s hm
    rw [show (m,(v (K := K)^s) w) =
        (m,(0 : ℕ → A.neg)) + ((0 : ℕ → A.neg),(v (K := K)^s) w) by simp,
      map_add,shift_bands A h hp hb,add_zero] at hb'
    refine ⟨m,hb',remainder A hs a m 0 0 w ?_⟩
    simpa using hm

variable [FiniteDimensional K V]

theorem both (h : A.I) (hp : Pure A) {b s : ℕ} (hb : b ≤ R+1) (hs : 0 < s) (a : ℕ) :
    finrank K (range (trial A s a b)) =
      s * finrank K A.neg + finrank K (range (theta A a b)) := by
  rw [trial,two_ranks,all_corners A h hp hb hs,band_rank A h hp hb]

theorem single (h : A.I) (hp : Pure A) {b s : ℕ} (he : b+s = R+1)
    (hs : 0 < s) (a : ℕ) :
    finrank K (range ((trial A s a b).comp (LinearMap.inl K _ _))) + (pencil A).k (b+s) =
      s * finrank K A.neg + (pencil A).k b +
        finrank K ((ker (eta A)).map (theta A a b)) := by
  have hb : b ≤ R+1 := by omega
  have hr := two_ranks ((bands A b s).comp (LinearMap.inl K _ _))
    ((remnant A s a b).comp (LinearMap.inl K _ _))
  rw [only_corners A h hp he hs] at hr
  rw [show (trial A s a b).comp (LinearMap.inl K _ _) =
    ((bands A b s).comp (LinearMap.inl K _ _)).prod
      ((remnant A s a b).comp (LinearMap.inl K _ _)) from rfl,hr, add_comm b s,
    add_right_comm,one_rank A h hp hb]

theorem part_size (a b : ℕ) :
    finrank K (range (part A a b)) + (pencil A).k b = (pencil A).k (b+a) := by
  rw [part, ← comp_assoc,range_comp (g A),range_eq_top.mpr (surj A),Submodule.map_top]
  exact rank_step (t A) a b

theorem diagonal_gain (h : A.I) (hp : Pure A) (hn : PureN A)
    {b s a : ℕ} (he : b+s = R+1) (hs : 0 < s) (ha : a ≤ b) :
    finrank K (range ((trial A s a b).comp (LinearMap.inl K _ _))) + (pencil A).k (b+(s+a)) =
      finrank K (range (trial A s a b)) + (pencil A).k b := by
  rw [← part_size,← add_assoc,lose_rank _ _ (saturated A h hp hn he hs ha)]

end Pair

end TiedBlocks

end
end CommutingLifts
