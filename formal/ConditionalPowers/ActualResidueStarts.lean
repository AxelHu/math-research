import ConditionalPowers.FavorableResidue
import ConditionalPowers.HistoryConcentration
import Mathlib.Tactic
noncomputable section
open Set Real Finset
open scoped Classical
namespace ConditionalPowers.ActualResidueStarts
/-- The favorable-residue lemma counts potential starts up to N-1,
while the Gaussian step requires a *whole* length-h block. Removing
the final, possibly incomplete start loses at most one, not h. -/
theorem complete_blocks (N h:ℕ) (hh:0<h) (r:Fin h) (g:ℕ→ℝ) (hg₀:∀ n,0≤g n) (hg₁:∀ n,g n≤1) :
    (∑ n:Fin N with n.val%h=r.val,g n.val)≤(∑ t∈range ((N-r.val)/h),g (r.val+t*h))+1 := by
  let S:=univ.filter (fun n:Fin N=>n.val%h=r.val)
  let L:=(N-r.val)/h
  let f:=fun n:Fin N=>n.val/h
  have he (n:Fin N) (hn:n∈S):r.val+f n*h=n.val:=by
    have eq: n.val%h=r.val:=(mem_filter.mp hn).2
    calc
      _ = n.val%h+h*(n.val/h):=by rw [eq,mul_comm]
      _ = n.val:=Nat.mod_add_div ..
  have hf:Set.InjOn f (S:Set (Fin N)) :=by
    intro x hx y hy hxy;apply Fin.ext;rw [←he x hx,←he y hy,hxy]
  have hsub : S.image f⊆range (L+1):=by
    rintro t ht;obtain ⟨n,hn,rfl⟩:=mem_image.mp ht
    apply Finset.mem_range.mpr;apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hh).mpr
    have H:=he n hn;have Hn:=n.isLt;omega
  change (∑ n∈S,g n.val)≤_
  calc
    _ = ∑ n∈S,g (r.val+f n*h):=sum_congr rfl (fun n hn=>by rw [he n hn])
    _ = ∑ t∈S.image f,g (r.val+t*h):=(sum_image (f:=fun t=>g (r.val+t*h)) hf).symm
    _ ≤ ∑ t∈range (L+1),g (r.val+t*h):=sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hg₀ _)
    _ ≤ _ :=by rw [sum_range_succ];exact add_le_add le_rfl (hg₁ _)

theorem favorable {q h N:ℕ} (hq:0<q) (hh:0<h) (bad:Fin q→ℕ→Bool) (γ:ℝ)
    (hb:∀ j,∑ n∈range N,HistoryConcentration.bit (bad j n)≤γ*N) :
    let g:=fun n=>if 2*(∑ j,HistoryConcentration.bit (bad j n))≤(q:ℝ) then (1:ℝ) else 0
    ∃ r:Fin h,(1-2*γ)*N/(h:ℝ)-1≤∑ t∈range ((N-r.val)/h),g (r.val+t*h) := by
  intro g
  letI : Nonempty (Fin q):=⟨⟨0,hq⟩⟩
  letI : Nonempty (Fin h):=⟨⟨0,hh⟩⟩
  let residue:=fun n:Fin N=>(⟨n.val%h,Nat.mod_lt _ hh⟩:Fin h)
  obtain ⟨r,hr⟩:=FavorableResidue.favorable_residue (γ:=γ) (fun j (n:Fin N)=>HistoryConcentration.bit (bad j n))
    (fun j n=>by dsimp [HistoryConcentration.bit];split <;> norm_num)
    (fun j=>by rw [Fintype.card_fin]; change (∑ n:Fin N,HistoryConcentration.bit (bad j n.val))≤_;rw [Fin.sum_univ_eq_sum_range (fun n=>HistoryConcentration.bit (bad j n))];exact hb j) residue
  have he (n:Fin N): residue n=r ↔ n.val%h=r.val := Fin.ext_iff
  have hh':(1-2*γ)*N/(h:ℝ)≤∑ n:Fin N with n.val%h=r.val,g n.val:=by
    simpa only [he,g,Fintype.card_fin] using hr
  have H:=complete_blocks N h hh r g (fun n=>by dsimp [g];split <;> norm_num) (fun n=>by dsimp [g];split <;> norm_num)
  refine ⟨r,?_⟩;linarith
#print axioms favorable
end ConditionalPowers.ActualResidueStarts
