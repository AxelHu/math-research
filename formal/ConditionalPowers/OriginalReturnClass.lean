import ConditionalPowers.OriginalReturnGeometry

/-! A synchronized tuple is one literal similarity of the product of
the arms, with the sup norm on this intermediate coordinate space.
No orthogonality is needed of the eventual change of coordinates. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies RealStopGeometry OriginalReturnWords OriginalReturnGeometry
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Space (S : Base F) := ∀ i, S.T i

def carrier (S : Base F) : Set (Space S) := range (eval S.E)

theorem mem_iff (S : Base F) (x : Space S) :
    x ∈ carrier S ↔ ∀ i, x i ∈ range (S.E i) := by
  constructor
  · rintro ⟨z,rfl⟩ i
    exact mem_range_self (z i)
  · intro h
    choose z hz using h
    exact ⟨z,funext hz⟩

theorem compact (S : Base F) : IsCompact (carrier S) := isCompact_range S.continuous

theorem point (S : Base F) : (carrier S).Nonempty :=
  ⟨_, mem_range_self (f := eval S.E) (fun i _ => S.pad i)⟩

theorem diameter (S : Base F) {x y : Space S} (hx : x ∈ carrier S) (hy : y ∈ carrier S) :
    dist x y ≤ 2*S.R := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [S.radius z,S.radius w])

def linear (S : Base F) (w : Words S.A) : Space S →L[ℝ] Space S :=
  ContinuousLinearMap.pi fun i => (lin (S.L i) (w i)).comp (ContinuousLinearMap.proj i)

def translation (S : Base F) (w : Words S.A) : Space S :=
  fun i => offset (S.L i) (S.b i) (w i)

def applyWord (S : Base F) (w : Words S.A) (x : Space S) : Space S :=
  translation S w + linear S w x

theorem apply_i (S : Base F) (w : Words S.A) (x : Space S) (i : S.J) :
    applyWord S w x i = act (S.L i) (S.b i) (w i) (x i) := rfl

theorem concatenate (S : Base F) (w v : Words S.A) (x : Space S) :
    applyWord S (join w v) x = applyWord S w (applyWord S v x) := by
  funext i
  exact act_append _ _ _ _ _

theorem stable (S : Base F) (w : Words S.A) :
    MapsTo (applyWord S w) (carrier S) (carrier S) := by
  intro x hx
  rw [mem_iff]
  intro i
  exact on_code (S.L i) (S.b i) (S.E i) (S.recurse i) (w i) ((mem_iff S x).mp hx i)

theorem linear_i (S : Base F) (w : Words S.A) (x : Space S) (i : S.J) :
    ‖linear S w x i‖ = exp (-elapsed S.d w i) * ‖x i‖ :=
  lin_scale (S.L i) (S.d i) (S.similar i) (w i) (x i)

theorem scaled (S : Base F) {w : Words S.A} {t : ℝ} (hw : Same S.d w t)
    (x : Space S) : ‖linear S w x‖ = exp (-t) * ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [linear_i,hw]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (exp_pos _).le
  · rw [mul_comm, ← le_div_iff₀ (exp_pos _)]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [le_div_iff₀ (exp_pos _),mul_comm,←hw i,←linear_i]
    exact norm_le_pi_norm _ _

theorem shrink (S : Base F) {w : Words S.A} {t : ℝ} (hw : ∀ i, t ≤ elapsed S.d w i)
    (x y : Space S) :
    dist (applyWord S w x) (applyWord S w y) ≤ exp (-t) * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,applyWord,applyWord,add_sub_add_left_eq_sub,←map_sub]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [linear_i]
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (hw i))) (norm_le_pi_norm _ _)
    (norm_nonneg _) (exp_pos _).le

structure Block (S : Base F) where
  letters : Words S.A
  time : ℝ
  pos : 0 < time
  sync : Same S.d letters time

end ConditionalPowers.OriginalReturnClass
