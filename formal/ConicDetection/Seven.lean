import ConicDetection.CrossRatio

/-!
# Four-copy certificates with seven physical sites

Explicit transport of a full witness to any seven sites, and of either
double-root chart to the seven distinct sites. No tangent equation is
imposed on the physical moment.
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F] {q : Sites F} {p : Fin 7 → Option F}

def front (q : Sites F) : Fin 7 → Option F := q.pts ∘ Fin.castSucc

private theorem five_front (hp : Function.Injective (front q)) : Five (front q) :=
  ⟨⟨0,rfl⟩, ⟨1,rfl⟩, ⟨2,rfl⟩, q.a, q.b, ⟨3,rfl⟩, ⟨4,rfl⟩,
    fun h => hp.ne (by decide : (3 : Fin 7) ≠ 1) (congrArg some h),
    fun h => hp.ne (by decide : (3 : Fin 7) ≠ 2) (congrArg some h),
    fun h => hp.ne (by decide : (4 : Fin 7) ≠ 1) (congrArg some h),
    fun h => hp.ne (by decide : (4 : Fin 7) ≠ 2) (congrArg some h),
    fun h => hp.ne (by decide : (3 : Fin 7) ≠ 4) (congrArg some h)⟩

theorem tangent_detects (h2 : (2 : F) ≠ 0) (hp : Function.Injective (front q))
    (hd : q.e = q.d) (hc : Chart .I q ∨ Chart .J q) :
    Detects .I q ∨ Detects .J q := by
  obtain ⟨a,b,c,d,e⟩ := q
  change e = d at hd
  subst e
  rcases hc with h|h
  · left
    apply detects_I h2 _ _ _ h
    · exact fun he => hp.ne (by decide : (3 : Fin 7) ≠ 1) (congrArg some he)
    · exact fun he => hp.ne (by decide : (5 : Fin 7) ≠ 6) (congrArg some he)
    · exact fun he => hp.ne (by decide : (5 : Fin 7) ≠ 2) (congrArg some he)
  · right
    apply detects_J h2 _ _ _ _ _ _ h
    · exact fun he => hp.ne (by decide : (3 : Fin 7) ≠ 2) (congrArg some he)
    · exact fun he => hp.ne (by decide : (4 : Fin 7) ≠ 1) (congrArg some he)
    · exact fun he => hp.ne (by decide : (6 : Fin 7) ≠ 1) (congrArg some he)
    · exact fun he => hp.ne (by decide : (4 : Fin 7) ≠ 2) (congrArg some he)
    · exact fun he => hp.ne (by decide : (6 : Fin 7) ≠ 2) (congrArg some he)
    · exact fun he => hp.ne (by decide : (4 : Fin 7) ≠ 6) (congrArg some he)

variable [DecidableEq F] [Fintype F] {ψ : AddChar F ℂ}

theorem tangent_effective (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hp : Function.Injective p) {g : Frame F} (hg : g.det ≠ 0)
    (he : g.act ∘ p = front q) (hd : q.e = q.d) (hc : Chart .I q ∨ Chart .J q) :
    ∃ π : Fin 7 → Equiv.Perm (Fin 4), Effective p π π ψ := by
  have hinj : Function.Injective (front q) := he ▸ (g.injective hg).comp hp
  have hf := five_front hinj
  rw [← he] at hf
  have restrict (l : Layout) (h : Detects l q) :
      Effective p (wire l ∘ Fin.castSucc) (wire l ∘ Fin.castSucc) ψ := by
    rw [effective_change hF hψ hg hf, he]
    exact restricted_effective hF hψ h Fin.castSucc
  rcases tangent_detects (Ring.two_ne_zero hF) hinj hd hc with h|h
  · exact ⟨_,restrict .I h⟩
  · exact ⟨_,restrict .J h⟩

/-- A distinct eighth site may be deleted at any position. -/
theorem extension_effective (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    {u : Fin 8 → Option F} (hu : Function.Injective u) (f : Fin 7 → Fin 8)
    {l : Layout} (hc : Chart l (cross u)) :
    Effective (u ∘ f) (wire l ∘ f) (wire l ∘ f) ψ := by
  obtain ⟨X,Y,hm,hd⟩ := (effective_iff hF hψ).mp ((cross_ratio_iff l hF hψ hu).mpr hc)
  exact (effective_iff hF hψ).mpr ⟨X,Y,fun j => hm (f j), hd⟩

end ConicDetection.Four
