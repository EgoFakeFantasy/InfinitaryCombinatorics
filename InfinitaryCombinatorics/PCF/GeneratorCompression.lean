import InfinitaryCombinatorics.PCF.JechGenerators
import InfinitaryCombinatorics.PCF.FirstSupportCut

/-!
# Compressing sets of original coordinates by actual generator labels

Two uses of compactness have to be performed with the same family of
generators. The intermediate labels are original factors, which is why
the member form of transitivity suffices even for a large spectrum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {B : Cardinal.{u} → Set I}
  {S T : Set I} {τ : Cardinal.{u}}

/-- A generator cover by labels from the restricted spectrum. -/
theorem JechSystem.compact_cover [Nonempty I] (h : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (S : Set I) :
    ∃ F : Finset Cardinal.{u}, (∀ ν ∈ F, OnSupport a S ν) ∧
      ∀ i ∈ S, ∃ ν ∈ F, i ∈ B ν := by
  classical
  obtain ⟨b,_,hb,_⟩ := progressive_enumeration hr hp
  obtain ⟨F,hF,hc⟩ := finite_cover hr hp (B := B ∘ b) (fun ν => (hb ν).mp)
    (fun x => h.generates _) S
  refine ⟨F.image b,fun ν hv => ?_,fun i hi => ?_⟩
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact hF x hx
  obtain ⟨x,hx,hix⟩ := mem_iUnion₂.mp (hc hi)
  exact ⟨b x,Finset.mem_image_of_mem _ hx,hix⟩

/-- Replacing a support by labels of generators covering it
preserves the top if the replacements lie inside that top generator. -/
theorem JechSystem.compress (h : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : OnSupport a S τ) (ht : T ⊆ B τ)
    (hc : ∀ i ∈ S, ∃ j ∈ T, i ∈ B (a j)) : OnSupport a T τ := by
  classical
  obtain ⟨i,_,_⟩ := hs.lower hr
  letI : Nonempty I := ⟨i⟩
  obtain ⟨b,_,hb,_⟩ := progressive_enumeration hr hp
  obtain ⟨F,hF,hcov⟩ := finite_cover hr hp (B := B ∘ b) (fun ν => (hb ν).mp)
    (fun x => h.generates _) T
  obtain ⟨U,hu,hn,htcf⟩ := hs
  have ev := (hu.small_or_compl_small S).resolve_left hn
  obtain ⟨x,hx,he⟩ := hu.exists_eventually_of_finset_cover
    (P := fun x i => i ∈ B (b x)) F (U.eventually_mono ev fun i hi => by
      obtain ⟨j,hj,hij⟩ := hc i hi
      obtain ⟨x,hx,hjx⟩ := mem_iUnion₂.mp (hcov hj)
      exact ⟨x,hx,h.transitive (b x) j hjx hij⟩)
  have hpos : ¬ U.Small (B (b x)) := fun hs =>
    hu.not_small_and_compl_small _ ⟨hs,he⟩
  have hle := Order.lt_succ_iff.mp ((cofBelow_iff a htcf _).mp
    ((h.generates (b x)).small U hu hpos))
  have hge := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp
    (h.generates τ).small _ ((hF x hx).mono ht))
  rw [le_antisymm hle hge]
  exact hF x hx

end InfinitaryCombinatorics.PCF
