import InfinitaryCombinatorics.PCF.LateCutFront

/-!
# An actual stationary palette dichotomy, not a simultaneous derivative assumption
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
def HasSecondCutDifference (k : Point δ → Cardinal.{u}) (E T : Set (Point δ)) : Prop :=
  ∀ S ⊆ T, PcfProject.Stationary S → PcfProject.Stationary (lateFront k S \ lateFront k E)

theorem FiniteRowClub.second_difference (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ)
    (hn : ¬ CutSelfReturn (allLateCuts k) hd hu) :
    ∃ C E G d T, CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
      T ⊆ lateFront k E ∧ PcfProject.Stationary T ∧ HasSecondCutDifference k E T := by
  classical
  have hn' := mt (cutSelfReturn_iff (allLateCuts.ultra (k := k)) hd hu).mpr hn
  unfold CutColorEdge at hn'
  obtain ⟨L,hl⟩ := not_forall.mp hn'
  obtain ⟨hL,hcol'⟩ := not_forall.mp hl
  letI : Fintype L := hL
  obtain ⟨c,hc'⟩ := not_forall.mp hcol'
  obtain ⟨D,hD⟩ := not_forall.mp hc'
  obtain ⟨hD,hcol⟩ := Classical.not_imp.mp hD
  obtain ⟨S,hs,hmin⟩ := rowColors.exists_minimum hd hu c (lateFront k)
  obtain ⟨C,E,G,d,a,hE,h,q,_,_,w,_⟩ := hf.panel_reservoir hm hd hu hk hb hg hc he hw hbad hs
  have hmin' (T : Set (Point δ)) (ht : PcfProject.Stationary T) :
      ¬ rowColors c (lateFront k T) ⊂ rowColors c (lateFront k E) := by
    intro h'
    exact hmin T ht (⟨h'.1.trans (rowColors.mono (lateFront.mono hE)),fun hsub => h'.2 ((rowColors.mono (lateFront.mono hE)).trans hsub)⟩)
  obtain ⟨T,hT,hst,ht⟩ := CutColorEdge.escape hd hu hD c hcol w.late hmin'
  exact ⟨C,E,G,d,T,h,q,hT,hst,ht⟩

end InfinitaryCombinatorics.PCF
