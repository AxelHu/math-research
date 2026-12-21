import ConicDetection.FiveFormula
import ConicDetection.NoRepeats

/-!
# Completeness of the two-scalar representation

At output 0 two input rows are each matched at two different sites.
The two differences therefore lie on prescribed lines. After subtracting
a model with the same differences, a repeated input row forces the
remaining solution to be a common translation.
-/

namespace ConicDetection.Three.Five

open PhaseDetection.Refinement

variable {F J : Type*} [Field F] (e : Labeling J) (p : J → Option F)

private theorem roots [DecidableEq J] {X Y : Fin 3 → Quad F}
    (h : Match (read p) (firstPerm e) (firstPerm e) X Y)
    (k : Fin 3) (hk : k ≠ 2) :
    ∀ t ∈ ({slot e (.inl k), slot e (.inr k)} : Finset J),
      read p t (X (twist e k) - Y 0) = 0 := by
  classical
  intro t ht
  rw [map_sub, sub_eq_zero, (h t 0).1]
  suffices firstPerm e t 0 = twist e k by rw [this]
  rcases Finset.mem_insert.mp ht with rfl | ht
  · rw [arranged e (by simp [missing])]
    change twist e (0+k) = _
    rw [zero_add]
  · rw [Finset.mem_singleton.mp ht, arranged e (by simp [missing,hk])]
    change twist e (k-0) = _
    rw [sub_zero]

variable [Fintype J]

private theorem detector (hF : ringChar F ≠ 2)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) :
    defect (phase F) (rows e p (0,1,1)).1 (rows e p (0,1,1)).2 ≠ 0 := by
  rw [formula e p hn hp]
  simpa only [mul_one] using scale_ne e p hF hp

private theorem direction_ne (hF : ringChar F ≠ 2)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) (k : Fin 3) :
    (rows e p (0,1,1)).1 (twist e k) - (rows e p (0,1,1)).2 0 ≠ 0 := by
  classical
  exact sub_ne_zero.mpr (Near.disjoint (conic_agreement hp)
    (by rw [Fintype.card_fin, hn]; decide) (diagonal e p (0,1,1))
    (f := phase F) (sub_ne_zero.mp (detector e p hF hn hp)) _ _)

private theorem direction (hF : ringChar F ≠ 2)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) {X Y : Fin 3 → Quad F}
    (h : Match (read p) (firstPerm e) (firstPerm e) X Y)
    (k : Fin 3) (hk : k ≠ 2) :
    ∃ a : F, X (twist e k) - Y 0 =
      a • ((rows e p (0,1,1)).1 (twist e k) - (rows e p (0,1,1)).2 0) := by
  classical
  have hne := slot_ne e (a := .inl k) (b := .inr k) (by simp [missing])
    (by simp [missing,hk]) (by simp)
  exact (conic_agreement hp).common_line (by omega)
    {slot e (.inl k), slot e (.inr k)} (by simp [hne]) (direction_ne e p hF hn hp k)
    (roots e p (diagonal e p (0,1,1)) k hk) _ (roots e p h k hk)

theorem rows_injective (hF : ringChar F ≠ 2)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) :
    Function.Injective (rows e p) := by
  have h0 := direction_ne e p hF hn hp 0
  have h1 := direction_ne e p hF hn hp 1
  rw [at_zero, one_smul] at h0
  rw [at_one, one_smul] at h1
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have hw := anchor e p z
  have hu := at_zero e p z
  have hv := at_one e p z
  rw [hz] at hw hu hv
  change (0 : Quad F) = z.1 at hw
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sub_zero] at hu hv
  exact Prod.ext hw.symm (Prod.ext ((smul_eq_zero.mp hu.symm).resolve_right h0)
    ((smul_eq_zero.mp hv.symm).resolve_right h1))

theorem rows_complete (hF : ringChar F ≠ 2) (hn : Fintype.card J = 5)
    (hp : Function.Injective p) {X Y : Fin 3 → Quad F}
    (h : Match (read p) (firstPerm e) (firstPerm e) X Y) :
    ∃ z, rows e p z = (X,Y) := by
  classical
  obtain ⟨u,hu⟩ := direction e p hF hn hp h 0 (by decide)
  obtain ⟨v,hv⟩ := direction e p hF hn hp h 1 (by decide)
  let z := (Y 0,u,v)
  have h0 : X (twist e 0) = (rows e p z).1 (twist e 0) := by
    rw [at_zero, one_smul] at hu
    have h' := at_zero e p z
    rw [anchor] at h'
    exact sub_left_inj.mp (hu.trans h'.symm)
  have h1 : X (twist e 1) = (rows e p z).1 (twist e 1) := by
    rw [at_one, one_smul] at hv
    have h' := at_one e p z
    rw [anchor] at h'
    exact sub_left_inj.mp (hv.trans h'.symm)
  have hz : (X,Y) - rows e p z ∈ matchingSpace (read p) (firstPerm e) (firstPerm e) :=
    (matchingSpace (read p) (firstPerm e) (firstPerm e)).sub_mem
      (show (X,Y) ∈ matchingSpace (read p) (firstPerm e) (firstPerm e) from h)
      (show rows e p z ∈ matchingSpace (read p) (firstPerm e) (firstPerm e) from diagonal e p z)
  have he : (X - (rows e p z).1) (twist e 0) = (X - (rows e p z).1) (twist e 1) := by
    simp only [Pi.sub_apply,h0,h1,sub_self]
  obtain ⟨w,hw,hw'⟩ := Near.repeated (conic_agreement hp)
    (by rw [Fintype.card_fin,hn]; decide) (by omega) (diagonal e p (0,1,1))
    (f := phase F) (sub_ne_zero.mp (detector e p hF hn hp))
    (U := X - (rows e p z).1) (W := Y - (rows e p z).2) hz
    ((twist e).injective.ne (by decide : (0 : Fin 3) ≠ 1)) he
  have hw0 : w = 0 := by
    rw [← hw (twist e 0), Pi.sub_apply, h0, sub_self]
  subst w
  refine ⟨z, ?_⟩
  apply Prod.ext
  · exact funext fun i => (sub_eq_zero.mp (hw i)).symm
  · exact funext fun i => (sub_eq_zero.mp (hw' i)).symm

noncomputable def plane (hF : ringChar F ≠ 2) (hn : Fintype.card J = 5)
    (hp : Function.Injective p) :
    (Quad F × F × F) ≃ₗ[F] matchingSpace (read p) (firstPerm e) (firstPerm e) := by
  let f := (rows e p).codRestrict (matchingSpace (read p) (firstPerm e) (firstPerm e))
    (diagonal e p)
  apply LinearEquiv.ofBijective f
  constructor
  · exact fun _ _ h => rows_injective e p hF hn hp (congrArg Subtype.val h)
  · rintro ⟨⟨X,Y⟩,h⟩
    obtain ⟨z,hz⟩ := rows_complete e p hF hn hp h
    exact ⟨z,Subtype.ext hz⟩

end ConicDetection.Three.Five
