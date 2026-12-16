import InfinitaryCombinatorics.PCF.MovingAddressQuotient

/-!
# A full law on a set of witnesses reads exactly the PCF of its label image
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem empty_image_iff (π : X → Z) (b : Z → Cardinal.{u}) :
    τ ∈ ReadingSet b ((Ideal.emptyOnly X).pushforward π) ↔ OnSupport b (range π) τ := by
  constructor
  · rintro ⟨L,hL,hl,ht⟩
    have he : L.Eventually (range π) := hl _ (fun x hx => hx (mem_range_self x))
    exact ⟨L,hL,fun hs => (hL.small_iff_not_eventually _).mp hs he,ht⟩
  rintro ⟨L,hL,hs,ht⟩
  have he : L.Eventually (range π) := (hL.small_or_compl_small _).resolve_left hs
  refine ⟨L,hL,fun _ hh => L.subset_small he ?_,ht⟩
  rintro _ hx ⟨x,rfl⟩
  exact hh x hx

theorem uniform_image (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hw : ∀ i, #Z < a i) (hb : ∀ z, (b z).IsRegular) (hz : ∀ z, #Z < b z)
    (hu : ∀ x, (W x).IsUltrafilterDual) (ht : ∀ x, HasTrueCofinality
      (frame a (W x)) (length (b (π x)))) :
    τ ∈ ReadingSet a ((Ideal.emptyOnly X).fubini W) ↔ OnSupport b (range π) τ := by
  have q : LabelQuotient a (Ideal.emptyOnly X) W π b :=
    ⟨hr,hp,hw,hb,hz,hu,(Ideal.emptyOnly X).eventually_of_forall ht⟩
  rw [q.spectrum]
  exact empty_image_iff π b

end InfinitaryCombinatorics.PCF
