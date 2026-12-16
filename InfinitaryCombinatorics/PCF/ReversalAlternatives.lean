import InfinitaryCombinatorics.PCF.ReversalSystem

/-!
# Self-return or true same-law reversals, with no change to the finite row spectra
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
theorem FiniteRowClub.reversal_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    CutSelfReturn (allLateCuts k) hd hu ∨
      ∃ C E G d T D a W s, CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
        ReversalSystem k μ E T D a W s := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨C,E,G,d,T,h,q,hT,ht,hr⟩ := hf.second_difference hm hd hu hk hb hg hc he hw hbad hn
  obtain ⟨S,hS,hs,a,W,v⟩ := lateFront.kernel hd hu hT ht
  obtain ⟨s,t⟩ := v.table h q
  obtain ⟨D,hD,hcl⟩ := closedAddresses_club hd hu s
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  exact ⟨C,E,G,d,S,D,a,W,s,h,q,q.stationary,hs,v,t,hD,hcl,
    fun H hH hh => stationary_inter_isClub hco (hr H (hH.trans hS) hh) hD,
    fun i hi h' _ _ u => v.reverse h q hd t h' (hcl i hi) u⟩

end InfinitaryCombinatorics.PCF
