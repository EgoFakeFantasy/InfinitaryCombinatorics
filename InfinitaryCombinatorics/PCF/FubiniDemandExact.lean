import InfinitaryCombinatorics.PCF.TriangleExclusion

/-!
# Preserving a prescribed proper source law before taking ultrafilters
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem sumDemand.exact {I Z : Type u} {L : Ideal I} {F : I → Ideal Z}
    {V : Ideal Z} (hF : ∀ i, (F i).IsUltrafilterDual)
    (he : (L.fubini F).Le V) : (sumDemand L F V).fubini F = V := by
  refine Ideal.ext fun S => ⟨?_,?_⟩
  · rintro ⟨T,hT,h⟩
    have hx : V.Small fun j => S j ∧ T j := by
      apply he
      refine L.subset_small h fun i hi => ⟨?_,?_⟩
      · exact fun hs => hi ((F i).subset_small hs fun _ hj => hj.1)
      exact ((hF i).small_or_compl_small T).resolve_left
        fun ht => hi ((F i).subset_small ht fun _ hj => hj.2)
    exact V.subset_small (V.union_small hx hT) fun j hj =>
      or_iff_not_imp_right.mpr fun hn => ⟨hj,not_not.mp hn⟩
  intro hS
  refine ⟨fun x => ¬ S x,V.subset_small hS fun _ hi => not_not.mp hi,?_⟩
  exact L.subset_small L.empty_small fun i hi =>
    (hi.1 ((F i).subset_small hi.2 fun _ hx h => h hx)).elim

theorem sumDemand.proper_left {I Z : Type u} {L : Ideal I} {F : I → Ideal Z}
    {V : Ideal Z} (hF : ∀ i, (F i).IsUltrafilterDual)
    (hv : V.IsProper) (he : (L.fubini F).Le V) : (sumDemand L F V).IsProper := by
  rw [← sumDemand.exact hF he] at hv
  exact fun hh => hv ((sumDemand L F V).subset_small hh fun _ _ => trivial)

end InfinitaryCombinatorics.PCF
