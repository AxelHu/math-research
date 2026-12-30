module
public import CommutingLifts.TiedBlocksFlag

/-!
# The divided-difference projection in the two-real-position case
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

def divided (y : End K V) : ℕ → End K (ℕ → V)
  | 0 => 0
  | b+1 => v * divided y b + lift (y^b)

theorem divided_delta (y : End K V) (b : ℕ) (z : ℕ → V) :
    delta y (divided y b z) = (v (K := K)^b) z - lift (y^b) z := by
  induction b with
  | zero =>
    rw [divided,LinearMap.zero_apply,map_zero,pow_zero,pow_zero,one_apply_eq_self]
    exact (sub_self _).symm
  | succ b ih =>
    have d (a : ℕ → V) : delta y (v (K := K) a) = v (K := K) (delta y a) := by
      rw [delta,LinearMap.sub_apply,LinearMap.sub_apply,lift_v,map_sub]
    rw [divided,LinearMap.add_apply,mul_apply_eq_comp,map_add,d,ih,
      map_sub,pow_succ',pow_succ' y,mul_apply_eq_comp]
    rw [delta,LinearMap.sub_apply]
    change _ + (v (K := K) (lift (y^b) z) - lift (y * y^b) z) = _
    abel

theorem factor (m : ℕ → A.neg) :
    lift A.neg.subtype (poly A m) = delta A.y (delta A.x (lift A.neg.subtype m)) := by
  have he : lift A.neg.subtype (lift (sigmaOp A) (v (K := K) m)) =
      lift A.x (v (K := K) (lift A.neg.subtype m)) +
      lift A.y (v (K := K) (lift A.neg.subtype m)) := by
    rw [← lift_v A.neg.subtype]
    rfl
  have hm : lift A.neg.subtype (lift (piOp A) m) =
      lift A.y (lift A.x (lift A.neg.subtype m)) :=
    funext fun _ => commuteAt A.xy _
  rw [poly, LinearMap.add_apply, LinearMap.sub_apply, pow_two, mul_apply_eq_comp,
    mul_apply_eq_comp,map_add,map_sub,he,hm,lift_v,lift_v]
  simp only [delta,LinearMap.sub_apply,map_sub,lift_v]
  abel

def strip (b : ℕ) : ((ℕ → A.neg) × (ℕ → A.neg)) →ₗ[K] (ℕ → V) :=
  (delta A.x).comp ((lift A.neg.subtype).comp (LinearMap.fst ..)) -
    (divided A.y b).comp ((lift A.neg.subtype).comp (LinearMap.snd ..))

theorem strip_eq (b : ℕ) (u : (ℕ → A.neg) × (ℕ → A.neg)) :
    delta A.y (strip A b u) = lift A.neg.subtype ((pencil A).joint b u) +
      lift (A.y^b) (lift A.neg.subtype u.2) := by
  change delta A.y (delta A.x (lift A.neg.subtype u.1) -
    divided A.y b (lift A.neg.subtype u.2)) =
    lift A.neg.subtype (poly A u.1 - (v (K := K)^b) u.2) + _
  rw [map_sub,← factor,divided_delta,map_sub (lift A.neg.subtype),lift_pow]
  abel

abbrev Dom := (ℕ → A.neg) × (ℕ → A.neg)

abbrev Outside (b l : ℕ) := (Fin l → A.neg) × (Fin l → V ⧸ range (A.y^b))

def bands (b l : ℕ) : Dom A →ₗ[K] Outside A b l :=
  ((front l).comp ((pencil A).joint b)).prod
    ((front l).comp ((lift (range (A.y^b)).mkQ).comp (strip A b)))

theorem test (h : A.I) (hp : Pure A) {b : ℕ} (hb : b ≤ R+1) (l : ℕ) (u : Dom A) :
    bands A b l u = 0 ↔ (pencil A).pack b l ((pencil A).joint b u) = 0 := by
  rw [Prod.ext_iff]
  exact (pencil A).bands A.yn _ (faithful A h hp hb) _ _ _ (strip_eq A b u)
    (by rw [← Pencil.lat_range]; exact ⟨u,rfl⟩)

variable [FiniteDimensional K V]

theorem band_rank (h : A.I) (hp : Pure A) {b : ℕ} (hb : b ≤ R+1) (l : ℕ) :
    finrank K (range (bands A b l)) = l * finrank K A.neg := by
  rw [← (pencil A).joint_rank b l]
  exact imageSize _ _ (test A h hp hb l)

theorem one_rank (h : A.I) (hp : Pure A) {b : ℕ} (hb : b ≤ R+1) (l : ℕ) :
    finrank K (range ((bands A b l).comp (LinearMap.inl K _ _))) + (pencil A).k (l+b) =
      l * finrank K A.neg + (pencil A).k b := by
  rw [← (pencil A).single_rank b l]
  refine congrArg (· + (pencil A).k (l+b)) (imageSize _ _ ?_)
  intro m
  rw [comp_apply,inl_apply,test A h hp hb, Pencil.joint_def,map_zero,sub_zero]
  rfl

end Pair

end TiedBlocks

end
end CommutingLifts
