import InfinitaryCombinatorics.PCF.CompletePanelSites

/-!
# The whole fiber over an arbitrary prescribed outer site ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
def siteCylinder (P : Point δ → Set (Ideal (Point δ))) (J : Ideal (Point δ)) :
    Ideal (CutFiber P) where
  Small A := J.Small fun i => ∃ U, ∃ h : U ∈ P i, A ⟨(i,U),h⟩
  empty_small := J.subset_small J.empty_small fun _ ⟨_,_,h⟩ => h
  subset_small := by
    rintro A B hh hsub
    exact J.subset_small hh fun _ ⟨U,hU,h⟩ => ⟨U,hU,hsub _ h⟩
  union_small := by
    rintro A B ha hb
    refine J.subset_small (J.union_small ha hb) ?_
    rintro _ ⟨U,hU,(h|h)⟩
    · exact Or.inl ⟨U,hU,h⟩
    exact Or.inr ⟨U,hU,h⟩

theorem siteCylinder.above (P : Point δ → Set (Ideal (Point δ))) (J : Ideal (Point δ)) :
    J.Le ((siteCylinder P J).pushforward CutFiber.site) :=
  fun _ ha => J.subset_small ha fun _ ⟨_,_,ht⟩ => ht

theorem siteCylinder.minimal (h : J.Le (K.pushforward CutFiber.site)) :
    (siteCylinder P J).Le K := by
  intro A ha
  exact K.subset_small (h _ ha) fun x hx => ⟨x.law,x.valid,hx⟩

theorem siteCylinder.shadow (w : ClubPressure E P) (J : Ideal (Point δ))
    (T : Set (Point δ)) :
    ((siteCylinder P J).fubini CutFiber.law).Small T ↔ J.Small (clubSites P T) := by
  constructor
  · intro hh
    refine J.subset_small hh ?_
    rintro i ⟨U,hU,h⟩
    exact ⟨U,hU,fun hs => ((w.cut i U hU).ultra.small_iff_not_eventually _).mp hs h⟩
  intro hh
  refine J.subset_small hh ?_
  rintro i ⟨U,hU,h⟩
  exact ⟨U,hU,((w.cut i U hU).ultra.small_or_compl_small T).resolve_left h⟩

end InfinitaryCombinatorics.PCF
