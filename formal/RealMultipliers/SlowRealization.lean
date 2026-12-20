import RealMultipliers.SlowGain
import RealMultipliers.Cost
import RealMultipliers.Affine
import RealMultipliers.ForcingWindow

/-! Trade length against transpositions directly. Each single swap in
a disjoint slot contributes a uniform logarithmic gain, independently
of the common padding needed to realize the prescribed length. -/

noncomputable section
open Filter Topology
namespace RealMultipliers.Example.Slow
open Letter Blocks

def Achieves (r b c δ : ℝ) (n k s : ℕ) : Prop :=
  ∃ u v : List Letter, u.length = n ∧ v.length = n ∧ Swaps s u v ∧
    (∀ j ≤ k, ∀ w : List Letter,
      (ordinary j u).count w = (ordinary j v).count w ∧
      (cyclic j u).count w = (cyclic j v).count w) ∧
    ∃ x ∈ disk, ∃ y ∈ disk, word (system r b c) u x = x ∧ word (system r b c) v y = y ∧
      δ < ‖deriv (word (system r b c) u) x / deriv (word (system r b c) v) y - 1‖

variable {r b c δ : ℝ} {n k s : ℕ}

theorem Achieves.failure (h : Achieves r b c δ n k s) :
    ¬Determines disk (system r b c) δ n k := by
  obtain ⟨u,v,hu,hv,_,hc,x,hx,y,hy,fx,fy,he⟩ := h
  intro hd
  exact he.not_ge (hd.2 u v hu hv (fun j _ hj w => (hc j hj w).2) x hx y hy fx fy)

variable (A : Parameters r b c)
include A

theorem realize (hk : r^k ≤ c*(1-r)/2) (hs : 0 < s) (hn : (2*k+3)*s ≤ n)
    (hδ : δ+1 < Real.exp (s*(weight r b c * r^k))) :
    Achieves r b c δ n k s := by
  let u := copies (pair k true) s
  let v := copies (pair k false) s
  let j := n-(2*k+3)*s
  let w := List.replicate j R
  have hmat := ((pair_matched k).repeated s).append (Matched.refl k w)
  have hsw : Swaps s (u++w) (v++w) := by
    simpa [u,v] using (swaps_repeat (pair_swaps k) s).context [] w
  have hlen : (u++w).length = n := by simp [u,w,pair_length,j,Nat.add_sub_of_le hn]
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hu := List.ne_nil_of_length_pos (show 0 < (u++w).length by rwa [hlen])
  have hv := List.ne_nil_of_length_pos (show 0 < (v++w).length by rw [← hsw.perm.length_eq, hlen]; assumption)
  obtain ⟨x,hx,fx⟩ := ((family A).embeds _ hu).fixed_exists disk_domain
  obtain ⟨y,hy,fy⟩ := ((family A).embeds _ hv).fixed_exists disk_domain
  refine ⟨u++w,v++w,hlen,hsw.perm.length_eq.symm.trans hlen,hsw,
    fun _ hj => hmat.ordinary_and_cyclic hj, x,hx,y,hy,fx,fy,?_⟩
  have hg : Gain r b c (expand (u++w)) (expand (v++w)) (s*(weight r b c * r^k)) := by
    simpa [u,v,w] using ((pair_gain A hk).repeated A s).append A (Gain.constant r b c j)
  rw [word_expand] at fx fy
  rw [word_expand,word_expand]
  have he := hδ.trans_le (hg.at_fixed A (expand_nonempty hu) (expand_nonempty hv) hx hy fx fy)
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
  rw [norm_one]
  linarith

theorem sharp (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ s : ℕ, 0 < s ∧ (s:ℝ) ≤ C/r^k ∧
      ∀ n : ℕ, C*k/r^k ≤ n → Achieves r b c δ n k s := by
  let H := Real.log (δ+2)
  let U := H / weight r b c + 1
  have hH : 0 < H := Real.log_pos (by linarith)
  have hr := A.pos
  have hw := weight_pos A
  have hU : 0 < U := by unfold U; positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le A.small).eventually_lt_const
    (half_pos (mul_pos A.second (sub_pos.mpr A.small)))
  refine ⟨5*U, by positivity, ?_⟩
  filter_upwards [ht, eventually_gt_atTop 0] with k hk hk'
  obtain ⟨s,hs,he,he'⟩ := repetitions hH hw (pow_pos hr k) (pow_le_one₀ hr.le A.small.le)
  have hc : (s:ℝ) ≤ U/r^k := (le_div_iff₀ (by positivity)).mpr he'
  refine ⟨s, hs, hc.trans (by gcongr; linarith), ?_⟩
  intro n hn
  apply realize A hk.le hs
  · have hu : (((2*k+3)*s : ℕ):ℝ) ≤ 5*U*k/r^k := by
      have kt : ((2*k+3 : ℕ):ℝ) ≤ 5*(k:ℝ) := by
        exact_mod_cast (show 2*k+3 ≤ 5*k by omega)
      rw [Nat.cast_mul]
      exact (mul_le_mul kt hc (by positivity) (by positivity)).trans_eq (by ring)
    exact_mod_cast hu.trans hn
  · apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr he)
    unfold H
    rw [Real.exp_log (by positivity)]
    linarith

theorem nonlinear : ¬AffineCoordinate disk (system r b c) := by
  intro aff
  obtain ⟨C, _, he⟩ := sharp A one_pos
  obtain ⟨k,s,_,_,hk⟩ := he.exists
  obtain ⟨u,v,_,_,hsw,_,x,hx,y,hy,fx,fy,hg⟩ := hk _ (Nat.le_ceil _)
  rw [(family A).permuted aff hsw.perm hx hy fx fy, div_self ((family A).word_regular v hy),
    sub_self, norm_zero] at hg
  exact zero_le_one.not_gt hg

end RealMultipliers.Example.Slow
