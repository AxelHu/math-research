import MultiplicativeConvolutions.FiniteEntropyCapacity
import MultiplicativeConvolutions.EntropyPopularEvents

/-! A neighbour budget upper-bounds entropy. It suffices that the total neighbour masses are bounded, not that the occupied cell itself has typical mass or avoids boundary points. -/
noncomputable section
namespace MultiplicativeConvolutions.NeighborEntropyBudget
open Set
open MultiplicativeConvolutions.FiniteEntropyChain MultiplicativeConvolutions.FiniteEntropyCapacity
open scoped Classical
variable {A : Type*} [Fintype A]
def bad (q : A→ℝ) (u : ℝ):=Finset.univ.filter (fun a=>q a<Real.exp (-u))
theorem entropy_budget (p q : A→ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i) (hm : ∑ i,p i=1)
    {N C u : ℝ} (hN : 0<N) (hcard : (Fintype.card A:ℝ)≤N) (hC : (∑ i,q i)≤C) (hu : 0≤u) :
    entropy p≤u+C+1+(∑ i∈bad q u,p i)*Real.log N:=by
  let T:=bad q u
  have hmem (i : A) : i∈T ↔ q i<Real.exp (-u):=by simp [T,bad]
  have hgood (i) (hi : i∈Tᶜ) : entropyTerm (p i)≤p i*u+q i:=by
    have hge : Real.exp (-u)≤q i:=le_of_not_gt (fun h=>(Finset.mem_compl.mp hi) ((hmem i).mpr h))
    have hpos:=(Real.exp_pos (-u)).trans_le hge
    have hh := entropyTerm_le_log_capacity (hp i) (inv_pos.mpr hpos)
    rw [Real.log_inv,one_div,inv_inv] at hh
    have hL : -Real.log (q i)≤u:=by
      have := Real.log_le_log (Real.exp_pos (-u)) hge
      rw [Real.log_exp] at this;linarith
    linarith only [hh,mul_le_mul_of_nonneg_left hL (hp i),hp i]
  have hbad (i) (_ : i∈T) : entropyTerm (p i)≤p i*Real.log N+1/N:=by
    linarith only [entropyTerm_le_log_capacity (hp i) hN,hp i]
  have hc : (T.card:ℝ)≤N:=(by exact_mod_cast T.card_le_univ : (T.card:ℝ)≤Fintype.card A).trans hcard
  have hb : (∑ i∈T,entropyTerm (p i))≤(∑ i∈T,p i)*Real.log N+1:=by
    have H:=Finset.sum_le_sum hbad
    rw [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,nsmul_eq_mul] at H
    have Hn : (T.card:ℝ)*(1/N)≤1:=by rw [mul_one_div];exact (div_le_one hN).mpr hc
    linarith only [H,Hn]
  have hg : (∑ i∈Tᶜ,entropyTerm (p i))≤u+C:=by
    have H:=Finset.sum_le_sum hgood
    rw [Finset.sum_add_distrib,←Finset.sum_mul] at H
    have Hm : (∑ i∈Tᶜ,p i)≤1:=hm ▸ Finset.sum_le_univ_sum_of_nonneg hp
    have Hq:=(Finset.sum_le_univ_sum_of_nonneg (s:=Tᶜ) hq).trans hC
    linarith only [H,mul_le_mul_of_nonneg_right Hm hu,Hq,one_mul u]
  rw [entropy,←Finset.sum_add_sum_compl T]
  linarith only [hb,hg]
end MultiplicativeConvolutions.NeighborEntropyBudget
