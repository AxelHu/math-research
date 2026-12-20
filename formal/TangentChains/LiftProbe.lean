import TangentChains.FirstVariation
import TangentChains.RowChange
import TangentChains.BallNormal

/-! The last ball detects the whole support at a point of
positive scale, including forms that vanish on the parameter axis. -/

noncomputable section
namespace TangentChains.Marked

variable {n : ℕ} {k : Fin n} {p : Space n} {b : Rows n} {F G : Space n →ₗ[ℝ] ℝ}

def probe (k : Fin n) (b : Rows n) (F : Space n →ₗ[ℝ] ℝ) : Vec n × ℝ →ₗ[ℝ] ℝ where
  toFun z := F (axis n) * (z.2 - orientation k * z.1 k) -
    (defect b)^2 * F (transverse n z.1)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,map_smul,
      RingHom.id_apply]
    ring

theorem probe_eval (k : Fin n) (b : Rows n) (F : Space n →ₗ[ℝ] ℝ) (x : Vec n) (u : ℝ) :
    probe k b F (x,u) = F (axis n) * (u - orientation k * x k) -
      (defect b)^2 * F (transverse n x) := rfl

theorem Supports.probe_normal (h : Supports k p F) (hk : k.val + 1 = n)
    (hb : b ∈ rows k) (hp : Fits p b) (hs : 0 < p.2.1) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x : Vec n, ∀ u : ℝ,
      probe k b F (x,u) = r * (pairing (b.1 k) x + b.2*u) := by
  refine ball_normal (probe k b F) hb.2 ?_
  intro x u hx
  have hu := h.variation hb hp hs (changeRow_mem hk hb hx)
  rw [changeRow_defect,changeRow_position,map_sub,map_sub] at hu
  rw [probe_eval,probe_eval]
  linarith only [hu]

theorem recover_support (h : Supports k p F) (g : Supports k p G)
    (hp : Fits p b) (hs : 0 < p.2.1) {c : ℝ}
    (he : ∀ x : Vec n, ∀ u : ℝ, probe k b F (x,u) = c * probe k b G (x,u)) :
    F = c • G := by
  have ha : F (axis n) = c * G (axis n) := by
    simpa [probe_eval] using he 0 1
  have hv (x : Vec n) : F (transverse n x) = c * G (transverse n x) := by
    have hh := he x 0
    rw [probe_eval,probe_eval,ha] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 (hp.defect_pos hs).ne')
    linarith only [hh]
  have hu : F (0,1,position b) = c * G (0,1,position b) := by
    have hf := h.2
    have hg := g.2
    rw [hp.eval,ha] at hf
    rw [hp.eval] at hg
    apply mul_left_cancel₀ hs.ne'
    linarith only [hf,congrArg (fun x => c*x) hg]
  apply LinearMap.ext
  intro q
  have hq : q = q.1 • axis n + q.2.1 • ((0,1,position b) : Space n)
      + transverse n (q.2.2 - q.2.1 • position b) := by
    apply Prod.ext
    · simp [axis,transverse]
    apply Prod.ext <;> simp [axis,transverse]
  rw [LinearMap.smul_apply,smul_eq_mul]
  rw [hq,map_add,map_add,map_smul,map_smul,map_add,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ha,hv,hu]
  ring

theorem unique_support (hk : k.val + 1 = n) (hp : p ∈ lifted k) (hs : 0 < p.2.1)
    (h : Supports k p F) (g : Supports k p G) (hf : F ≠ 0) (hg : G ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ F = c • G := by
  obtain ⟨b,hb,hw⟩ := hp
  obtain ⟨r,hr,hr'⟩ := h.probe_normal hk hb hw hs
  obtain ⟨t,ht,ht'⟩ := g.probe_normal hk hb hw hs
  have hrp : 0 < r := by
    refine lt_of_le_of_ne hr fun he => hf ?_
    rw [← zero_smul ℝ F]
    exact recover_support h h hw hs fun x u => by rw [hr',← he,zero_mul,zero_mul]
  have htp : 0 < t := by
    refine lt_of_le_of_ne ht fun he => hg ?_
    rw [← zero_smul ℝ G]
    exact recover_support g g hw hs fun x u => by rw [ht',← he,zero_mul,zero_mul]
  refine ⟨r/t,div_pos hrp htp,recover_support h g hw hs ?_⟩
  intro x u
  rw [hr',ht',← mul_assoc,div_mul_cancel₀ _ htp.ne']

end TangentChains.Marked
