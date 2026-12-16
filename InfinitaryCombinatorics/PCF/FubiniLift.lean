import InfinitaryCombinatorics.PCF.FubiniDemand

/-!
# Exact lifting through a fixed directed family of inner laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem sumDemand.proper {I Z : Type u} {L : Ideal I} {F : I → Ideal Z}
    {V : Ideal Z} (hF : ∀ i, (F i).IsUltrafilterDual)
    (hv : V.IsUltrafilterDual) (he : (L.fubini F).Le V) : (sumDemand L F V).IsProper := by
  rintro ⟨S,hS,hw⟩
  apply (hv.small_iff_not_eventually _).mp (he S _) hS
  change L.Eventually fun i => (F i).Small S
  refine L.subset_small hw fun i hi => ⟨trivial,?_⟩
  exact ((hF i).small_or_compl_small S).resolve_left hi

theorem sumDemand.lift {I Z : Type u} {L : Ideal I} {F : I → Ideal Z}
    {V : Ideal Z} (hF : ∀ i, (F i).IsUltrafilterDual)
    (hv : V.IsUltrafilterDual) (he : (L.fubini F).Le V) :
    ∃ K : Ideal I, K.IsUltrafilterDual ∧ L.Le K ∧ K.fubini F = V := by
  obtain ⟨K,hK,hle⟩ := exists_ultrafilterDual_ideal_extending _ (proper hF hv he)
  have hle' : V.Le (K.fubini F) := by
    intro S hS
    change K.Eventually fun i => (F i).Small S
    refine hle _ ⟨fun x => ¬ S x,V.subset_small hS fun _ hi => not_not.mp hi,?_⟩
    exact L.subset_small L.empty_small fun i hi =>
      (hi.1 ((F i).subset_small hi.2 fun _ hx h => h hx)).elim
  refine ⟨K,hK,Ideal.le_trans (above _ _ _) hle,Ideal.ext fun S => ⟨?_,hle' S⟩⟩
  intro hs
  exact (hv.small_or_compl_small S).resolve_right fun hn =>
    (hK.fubini F hF).not_small_and_compl_small S ⟨hs,hle' _ hn⟩

end InfinitaryCombinatorics.PCF
