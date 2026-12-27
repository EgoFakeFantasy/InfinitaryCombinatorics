import Formalizations.CHBracket.PowerLos

/-!
# The elementary diagonal map and the first nonconstant ordinal

For the internal normal measure, every regressive representative
below the identity is constant modulo the measure. The sequence
of complements used for diagonal intersection is an internal table.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

namespace Source
variable (S : Source κ)

def j (x : Z) : Z :=
  if h : x ∈ S.W.U then S.collapse (S.const ⟨x,h⟩) else ∅

theorem j_val (x : Val S.W) : S.j x.val = S.collapse (S.const x) := by
  rw [j,dite_eq_left x.property]

theorem maps {x : Z} (h : x ∈ S.W.U) : S.j x ∈ S.world.U := by
  rw [S.j_val ⟨x,h⟩]
  exact S.hit _

def embedding : Elementary S.W S.world where
  j := S.j
  maps := S.maps
  transfer φ ρ := by
    obtain ⟨i,h⟩ := (S.los φ (S.const ∘ ρ.bound) (S.const ∘ ρ.free)).exists
    refine (show Formula.satisfies ρ φ ↔ _ from h.symm).trans ?_
    apply iff_of_eq
    apply congrArg (fun η : Env S.world.M _ => Formula.satisfies η φ)
    apply congrArg₂ (@Env.mk S.world.M _)
    · exact funext fun k => Subtype.ext (S.j_val (ρ.bound k)).symm
    exact funext fun k => Subtype.ext (S.j_val (ρ.free k)).symm

abbrev point (i : Stage κ) := S.const (DefRel.input S.k i)

theorem regressive {a : S.T} (t : S.pred a S.diag) :
    ∃ i, a.f =ᶠ[S.U] (S.point i).f := by
  let G := graphOn fun j => (a.f j).val
  let p : Test 3 := .neg (.edge 2 0 1)
  obtain ⟨R,r,e⟩ := S.C.table p ![G] (by intro k;fin_cases k;exact a.graph)
    (fun i j => (a.f j).val ≠ idx i) (fun _ _ => not_congr graphOn_iff)
  let v := fun i : Stage κ => {j | rowOf R i j}
  have s : seriesCode v ∈ S.W.U := World.series S.k S.k r id fun _ => entries
  by_contra bad
  have m (i) : v i ∈ S.d.large := by
    refine (S.d.ultra (v i) (World.row_mem s i)).resolve_right fun h => ?_
    have u : ∀ᶠ j in S.U, j ∈ (v i)ᶜ :=
      ⟨_,h,Subset.rfl⟩
    exact bad ⟨i,u.mono fun j z => Subtype.ext (Classical.byContradiction
      (fun q => z ((e i j).mpr q)))⟩
  have d : ∀ᶠ j in S.U, ∀ i < j, j ∈ v i := ⟨_,S.normal v s m,Subset.rfl⟩
  obtain ⟨j,b,c⟩ := (d.and t).exists
  obtain ⟨i,p⟩ := below.mp (show (a.f j).val ∈ idx j from c)
  exact (e i.val j).mp (b _ i.property) p.symm

end Source

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
