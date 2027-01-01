import Escape.Conditioning

/-! # A bounded menu of steering words from a rank one limit -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section CompactTest

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]

lemma operators {A : ℕ → Module.End ℝ V} {B : Module.End ℝ V}
    (h : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (B x))) :
    Tendsto (fun n ↦ LinearMap.toContinuousLinearMap (A n))
      atTop (𝓝 (LinearMap.toContinuousLinearMap B)) := by
  obtain ⟨N⟩ := half_net V
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh : ∀ᶠ n in atTop, ∀ x ∈ N.nodes, dist (A n x) (B x) < ε/3 :=
    (eventually_all_finset N.nodes).mpr (fun x _ ↦ Metric.tendsto_nhds.mp (h x) _ (by positivity))
  filter_upwards [hh] with n hn
  rw [dist_eq_norm,← map_sub]
  refine lt_of_le_of_lt (N.control (A n-B) (M := ε/3) (by positivity) ?_) (by linarith)
  intro x hx
  rw [LinearMap.sub_apply,← dist_eq_norm]
  exact (hn _ hx).le

omit [FiniteDimensional ℝ V] in
theorem area_line (z : V) (r s : ℝ) : area (r • z) (s • z) = 0 := by
  rw [area,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  convert Real.sqrt_zero using 2
  ring

def bad (x : V) (c : ℝ) : Set ((V →L[ℝ] V) × Sphere V × Sphere V) :=
  {e | c * ‖e.1 x‖^2 ≤ area (e.1 e.2.1.val) (e.1 e.2.2.val)}

omit [FiniteDimensional ℝ V] in
theorem bad_closed (x : V) (c : ℝ) : IsClosed (bad x c) := by
  apply isClosed_le
  · fun_prop
  · unfold area
    fun_prop

theorem uniform_area {F : Module.End ℝ V} {A : ℕ → Module.End ℝ V}
    (h : ∀ y, Tendsto (fun n ↦ A n y) atTop (𝓝 (F y)))
    (hz : ∀ y z, area (F y) (F z) = 0) (hx : F x ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ y z, ‖y‖ = 1 → ‖z‖ = 1 →
      area (A n y) (A n z) < c * ‖A n x‖^2 := by
  letI := compact_unit V
  have h₀ : IsClosed (Prod.fst '' bad x c) :=
    isClosedMap_fst_of_compactSpace _ (bad_closed _ _)
  have h₁ : LinearMap.toContinuousLinearMap F ∈ (Prod.fst '' bad x c)ᶜ := by
    rintro ⟨⟨B,y,z⟩,hbad,he⟩
    change B = LinearMap.toContinuousLinearMap F at he
    subst B
    change c * ‖F x‖^2 ≤ area (F y.val) (F z.val) at hbad
    rw [hz] at hbad
    exact (mul_pos hc (pow_pos (norm_pos_iff.mpr hx) 2)).not_ge hbad
  filter_upwards [(operators h).eventually (h₀.isOpen_compl.mem_nhds h₁)] with n hn
  intro y z hy hz'
  exact lt_of_not_ge (fun he ↦ hn ⟨⟨LinearMap.toContinuousLinearMap (A n),⟨y,hy⟩,⟨z,hz'⟩⟩,he,rfl⟩)

end CompactTest

section Steering

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {L : Type*} {T : L → Action V}

omit [FiniteDimensional ℝ V] in
lemma product_pair (T : L → Action V) (u v : List L) (x : V) :
    product (plain T) (u ++ v) x = product (plain T) u (product (plain T) v x) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append,Irreducible.product,LinearMap.comp_apply,ih]

omit [FiniteDimensional ℝ V] in
lemma realize_word (T : L → Action V) (v : List L) :
    ∃ (n : ℕ) (w : Word L n), ∀ x, product (plain T) v x = walk T w x := by
  suffices h : ∀ (u : List L) (m : ℕ) (z : Word L m),
      ∃ (n : ℕ) (w : Word L n), ∀ x, walk T z (product (plain T) u x) = walk T w x by
    exact h v 0 (fun i ↦ Fin.elim0 i)
  intro u
  induction u with
  | nil => exact fun m z ↦ ⟨m,z,fun _ ↦ rfl⟩
  | cons i u ih =>
    intro m z
    obtain ⟨n,w,hw⟩ := ih (m+1) (Fin.cons i z)
    refine ⟨n,w,fun x ↦ ?_⟩
    rw [← hw,walk_cons]
    rfl

theorem steer (hs : Strong (plain T)) (pr : RankOneLimit (plain T)) (x : Sphere V) :
    ∃ (w : ℕ → List L) (c : ℕ → ℝ) (F : Module.End ℝ V),
      (∀ j, 0 < c j) ∧ F x.val ≠ 0 ∧ (∀ y z, area (F y) (F z) = 0) ∧
      ∀ y, Tendsto (fun j ↦ c j • product (plain T) (w j) y) atTop (𝓝 (F y)) := by
  obtain ⟨w,c,f,z,hc,hf,hz,ht⟩ := pr
  let X := Set.range fun v : List L ↦ product (plain T) v x.val
  have hi (i : L) : MapsTo (plain T i) X X := by
    rintro _ ⟨v,rfl⟩
    exact ⟨i::v,rfl⟩
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := hs.avoid_kernel hi (show x.val ∈ X from ⟨[],rfl⟩) (nz_unit x) hf
  let F := (f.comp (product (plain T) u)).smulRight z
  refine ⟨fun j ↦ w j ++ u,c,F,hc,smul_ne_zero hu hz,?_,?_⟩
  · intro y v
    unfold F
    rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply]
    exact area_line _ _ _
  · intro y
    refine (ht (product (plain T) u y)).congr' ?_
    filter_upwards with j
    rw [product_pair]

end Steering

section LowWord

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {L : Type*} {T : L → Action V}

lemma level_upper (hd : 1 < Module.finrank ℝ V) (B : Action V) (x : Sphere V)
    {c u : ℝ} (hc : 0 < c)
    (h : ∀ y z, ‖y‖ = 1 → ‖z‖ = 1 →
      area (c • B y) (c • B z) < Real.exp u * ‖c • B x.val‖^2) :
    level B x ≤ u := by
  rw [level_ratio hd,Real.log_le_iff_le_exp
    (div_pos (width_pos hd B x) (pow_pos (RowWalk.norm_pos _ x.property) 2)),
    div_le_iff₀ (pow_pos (RowWalk.norm_pos _ x.property) 2)]
  apply width_le _ _ x
  intro y z hy hz
  have hh := h y z hy hz
  rw [area_scale hc.le hc.le,norm_smul,Real.norm_of_nonneg hc.le,
    mul_pow,← sq,mul_left_comm (Real.exp u)] at hh
  exact le_of_mul_le_mul_left hh.le (sq_pos_of_pos hc)

theorem low_word (hd : 1 < Module.finrank ℝ V) (hs : Strong (plain T))
    (pr : RankOneLimit (plain T)) (v : ℝ) (x : Sphere V) :
    ∃ (n : ℕ) (w : Word L n), score x (walk T w) < v := by
  obtain ⟨s,c,F,hc,hx,hz,h⟩ := steer hs pr x
  let A : ℕ → Module.End ℝ V := fun j ↦ c j • product (plain T) (s j)
  obtain ⟨j,hj⟩ := (uniform_area (F := F) (A := A) h hz hx (exp_pos (v-1))).exists
  obtain ⟨n,w,hw⟩ := realize_word T (s j)
  refine ⟨n,w,lt_of_le_of_lt (level_upper hd (walk T w) x (hc j) ?_)
    (sub_lt_self v zero_lt_one)⟩
  intro y z hy hz'
  simp only [← hw]
  exact hj _ _ hy hz'

lemma score_continuous (B : Action V) : Continuous fun x : Sphere V ↦ score x B := by
  have h : Continuous fun x : Sphere V ↦ B x.val :=
    B.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  exact continuous_const.sub (continuous_const.mul
    (h.norm.log (fun x ↦ (RowWalk.norm_pos _ x.property).ne')))

variable [MeasurableSpace L] {p : Measure L}

theorem menu (hd : 1 < Module.finrank ℝ V) (hp : ∀ i, 0 < p.real {i})
    (hs : Strong (plain T)) (pr : RankOneLimit (plain T)) (v : ℝ) (x₀ : Sphere V) :
    ∃ (l : ℕ) (η : ℝ), 0 < l ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ x : Sphere V, ∃ (n : ℕ) (w : Word L n),
        n ≤ l ∧ η ≤ weight p w ∧ score x (walk T w) < v := by
  choose m w hw using low_word hd hs pr v
  let U (x : Sphere V) := {y | score y (walk T (w x)) < v}
  letI := compact_unit V
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ ↦ isOpen_lt (score_continuous _) continuous_const)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,hw x⟩)
  obtain ⟨u,hu,_⟩ := Set.mem_iUnion₂.mp (hs' (mem_univ x₀))
  obtain ⟨z,_,hz⟩ := s.exists_min_image (fun x ↦ weight p (w x)) ⟨u,hu⟩
  have hwz : 0 < weight p (w z) := Finset.prod_pos fun _ _ ↦ hp _
  refine ⟨(∑ x ∈ s, m x)+1,min (weight p (w z)) 1,Nat.succ_pos _,lt_min hwz zero_lt_one,
    min_le_right _ _,fun x ↦ ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs' (mem_univ x))
  exact ⟨m y,w y,(Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) hy).trans
    (Nat.le_succ _),(min_le_left _ _).trans (hz _ hy),hxy⟩

end LowWord

end Escape
end
