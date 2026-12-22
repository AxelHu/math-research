import CutOverlaps.PairChartWords

/-! A two-domain norm comparison after a rational change of
generators. Only a fixed multiplicative loss occurs at the two
endpoints of a product, independently of word length. -/

noncomputable section
open Set Metric Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Growth.Charted
open AnalyticOverlaps.Field Components Geometric

theorem absorb (k D m n : ℕ) {E : ℝ} (nn : 0 ≤ E) :
    (2:ℝ)^D * (2^((k+1)*((m+1)^n+(m+1)^n)) * (2^D*E)) ≤
      2^((D+k+1)*((m+1)^n+(m+1)^n))*E := by
  let Q := (m+1)^n
  have pos : 1 ≤ Q := one_le_pow₀ (by omega : 1 ≤ m+1)
  have cost : D + D ≤ D * (Q + Q) := by
    rw [mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) (Nat.le_mul_of_pos_right _ pos)
  rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ?_) nn
  change D + (k+1)*(Q+Q) + D ≤ (D+k+1)*(Q+Q)
  rw [add_assoc D k,add_mul D]
  omega

variable {A : Type*} [Finite A] [Nonempty A]
    {g : A → ℂ → ℂ} {I J Ω : Set ℂ} {H : ℂ → ℂ} [CompactSpace I] [CompactSpace J]
    (r : RegularSystem g I J) (h : Coordinate Ω H) (sub : J ⊆ Ω)
    (live : I.Nonempty) (letters : Quotients (fun a => rechart Ω H (g a)) (H '' J))

include h sub live letters

theorem comparison :
    ∃ k m : ℕ, ∀ (n : ℕ) (u v : Path A),
      difference r.outer n u v ≤
        (2:ℝ)^((k+1)*((m+1)^n+(m+1)^n)) * difference r.inner n u v := by
  obtain ⟨c,R,k,pos,inside,cost⟩ := disk r h sub live
  obtain ⟨D,bound⟩ := metric r h sub live
  have compact := r.compact.image_of_continuousOn (h.image_continuous sub)
  obtain ⟨m,⟨P⟩⟩ := letters.common compact ((live.mono r.sub).image H)
  have forward (a) : MapsTo (rechart Ω H (g a)) (H '' J) (H '' J) :=
    h.maps_rechart sub (fun _ hx => r.sub (r.forward a hx))
  let F := fun a => rechart Ω H (g a)
  refine ⟨D+k,m,fun n u v => ?_⟩
  have nn : 0 ≤ difference r.inner n u v := dist_nonneg
  have low (x : ℂ) (hx : x ∈ ball c R) :
      dist (composeMaps F n u x) (composeMaps F n v x) ≤
        (2:ℝ)^D * difference r.inner n u v := by
    obtain ⟨y,hy,rfl⟩ := inside hx
    unfold F
    rw [words r h sub n u (r.sub hy),words r h sub n v (r.sub hy)]
    exact (bound _ (r.stays n u (r.sub hy)) _ (r.stays n v (r.sub hy))).1.trans
      (mul_le_mul_of_nonneg_left ((r.close _ _ _ nn).mp le_rfl _ hy) (by positivity))
  rw [difference,Action.sup_le (mul_nonneg (by positivity) nn)]
  intro z
  rw [Subtype.dist_eq,r.outer_value,r.outer_value]
  have spread := (word P forward n u).spread (word P forward n v) pos
    (inside.trans (image_mono r.sub)) (mem_image_of_mem H z.property)
    (cost _ z.property) (mul_nonneg (by positivity) nn) low
  rw [words r h sub n u z.property,words r h sub n v z.property] at spread
  exact (bound _ (r.stays n u z.property) _ (r.stays n v z.property)).2.trans
    ((mul_le_mul_of_nonneg_left spread (by positivity)).trans (absorb k D m n nn))

theorem height_growth : HeightGrowth r := by
  obtain ⟨k,m,all⟩ := comparison r h sub live letters
  obtain ⟨a,pa,enough⟩ := index k m
  refine ⟨a,pa,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro u v positive
  have outer := positive.trans_le (inner_le_outer r.extension n u v)
  refine (logarithm outer positive (all n u v)).trans ?_
  rw [magnitude]
  exact_mod_cast enough n hn

end CutOverlaps.Growth.Charted
