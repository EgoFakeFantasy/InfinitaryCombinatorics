import Formalizations.CHBracket.SecondIndex

/-!
# The critical points of the two maps

Write κ₁ = j(κ). The predecessors of σ(κ) are exactly k applied to
the predecessors of κ₁. Membership induction makes this map the
identity below κ₁. The commuting equation then shows k moves κ₁.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}


namespace InternalPower.Source
variable (S : Source κ) (g : S.Listed)

theorem factor_fixes {x : Z} (h : x ∈ S.j (K κ)) : S.factor g x = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    apply ZFSet.ext
    intro z
    have b := World.down (S.maps S.k) h
    constructor
    · intro a
      have c := (S.second g).image_ordinal.isTransitive.subset_of_mem (S.in_second_index g h) a
      obtain ⟨y,m,rfl⟩ := (S.second_index_range g _).mp c
      have t := ((S.kMap g).member (World.down (S.maps S.k) m) b).mpr a
      rwa [ih y t m]
    intro a
    have c := S.image_ordinal.isTransitive.subset_of_mem h a
    have m := ((S.kMap g).member (World.down b a) b).mp a
    change S.factor g z ∈ S.factor g x at m
    rwa [ih z a c] at m

theorem sigma_seed : (S.second g).j (K κ) = S.j (K κ) := by
  apply ZFSet.ext
  intro z
  rw [S.second_index_range]
  exact ⟨fun ⟨_,h,e⟩ => e ▸ (S.factor_fixes g h).symm ▸ h,
    fun h => ⟨z,h,S.factor_fixes g h⟩⟩

theorem factor_moves : S.j (K κ) ∈ S.factor g (S.j (K κ)) := by
  have h := ((S.sigmaMap g).member S.xbase (S.maps S.k)).mp S.moves
  rw [← S.commute g S.k] at h
  change (S.second g).j (K κ) ∈ S.factor g (S.j (K κ)) at h
  rwa [S.sigma_seed g] at h

/-- Uses the actual sets of ordinals of all three transitive worlds. -/
theorem diagram :
    (∀ i : Stage κ, S.embedding.j (idx i) = idx i) ∧ K κ ∈ S.embedding.j (K κ) ∧
    (∀ x ∈ S.W.U, (S.kMap g).j (S.j x) = (S.sigmaMap g).j (S.j x)) ∧
    (∀ i : Stage κ, (S.sigmaMap g).j (idx i) = idx i) ∧
    (S.sigmaMap g).j (K κ) = S.j (K κ) ∧
    (∀ β ∈ S.j (K κ), (S.kMap g).j β = β) ∧
    S.j (K κ) ∈ (S.kMap g).j (S.j (K κ)) ∧
    (S.kMap g).j (K κ) ≠ (S.sigmaMap g).j (K κ) := by
  refine ⟨S.fixed,S.moves,fun _ => S.commute g,(S.second g).fixed,S.sigma_seed g,
    fun _ => S.factor_fixes g,S.factor_moves g,?_⟩
  change S.factor g (K κ) ≠ (S.second g).j (K κ)
  rw [S.first_seed, S.sigma_seed]
  intro e
  have h := S.moves
  rw [← e] at h
  exact ZFSet.mem_wf.irrefl.irrefl _ h

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
