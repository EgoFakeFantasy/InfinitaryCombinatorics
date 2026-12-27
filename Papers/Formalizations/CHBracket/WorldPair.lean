import Formalizations.CHBracket.WorldTest
import YesMetaZFC.SetTheory.SetConstruction

/-!
# Pairs and elementary images of definable subsets

The ordered pair tests expand into membership and equality. Their
readings use only transitivity of the underlying set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {n m : ℕ} {W V : World}

theorem World.kp (W : World) : W.M.Models KP := by
  refine ⟨W.theory.1,fun s hs => W.theory.2 s ?_⟩
  cases hs with
  | extensionality => exact .extensionality
  | emptySet => exact .emptySet
  | pairing => exact .pairing
  | union => exact .union
  | infinity => exact .infinity
  | foundation => exact .foundation
  | separation φ => exact .separation φ.toUnarySchema
  | collection φ => exact .collection φ.toBinarySchema

theorem World.two (W : World) {x y : Z} (hx : x ∈ W.U) (hy : y ∈ W.U) :
    ({x,y} : Z) ∈ W.U := by
  obtain ⟨c,hc⟩ := KP.exists_pair W.kp ⟨x,hx⟩ ⟨y,hy⟩
  suffices ({x,y} : Z) = c.val from this ▸ c.property
  apply ZFSet.ext
  intro d
  rw [ZFSet.mem_pair]
  by_cases hd : d ∈ W.U
  · exact ((hc ⟨d,hd⟩).trans (or_congr Subtype.ext_iff Subtype.ext_iff)).symm
  exact iff_of_false (fun t => hd (t.elim (fun r => r.symm ▸ hx) (fun r => r.symm ▸ hy)))
    (fun h => hd (down c.property h))

theorem World.singleton (W : World) {x : Z} (hx : x ∈ W.U) : ({x} : Z) ∈ W.U := by
  have e : ({x,x} : Z) = {x} :=
    ZFSet.ext fun _ => by rw [ZFSet.mem_pair,or_self,ZFSet.mem_singleton]
  rw [← e]
  exact W.two hx hx

theorem World.pair (W : World) {x y : Z} (hx : x ∈ W.U) (hy : y ∈ W.U) :
    x.pair y ∈ W.U := W.two (W.singleton hx) (W.two hx hy)

namespace Test

def sub (p : Test n) (σ : Fin n → Fin m) : Test m where
  form := p.form.rename σ
  closed := (Definitional.Formula.freeClosed_rename _ _).mpr p.closed
  eval W ρ := p.eval W (ρ ∘ σ)
  truth W ρ := by rw [Formula.satisfies_rename,p.truth]; rfl

def unordered (a i j : Fin n) : Test n :=
  (all (equiv (mem 0 a.succ) (either (eq 0 i.succ) (eq 0 j.succ)))).read
    (fun _ ρ => ρ a = ({ρ i,ρ j} : Z)) (by
      intro W ρ h
      change (∀ z ∈ W.U, z ∈ ρ a ↔ z = ρ i ∨ z = ρ j) ↔ _
      constructor
      · intro e
        apply ZFSet.ext
        intro z
        rw [ZFSet.mem_pair]
        by_cases hz : z ∈ W.U
        · exact e z hz
        exact iff_of_false (fun m => hz (World.down (h a) m))
          (fun t => hz (t.elim (fun r => r.symm ▸ h i) (fun r => r.symm ▸ h j)))
      · intro e z _
        rw [e,ZFSet.mem_pair])

def pair (a i j : Fin n) : Test n :=
  (all (equiv (mem 0 a.succ)
    (either (unordered 0 i.succ i.succ) (unordered 0 i.succ j.succ)))).read
    (fun _ ρ => ρ a = (ρ i).pair (ρ j)) (by
      intro W ρ h
      change (∀ z ∈ W.U, z ∈ ρ a ↔ z = ({ρ i,ρ i} : Z) ∨ z = ({ρ i,ρ j} : Z)) ↔ _
      have self (x : Z) : ({x,x} : Z) = {x} :=
        ZFSet.ext fun _ => by rw [ZFSet.mem_pair,or_self,ZFSet.mem_singleton]
      rw [self]
      constructor
      · intro e
        apply ZFSet.ext
        intro z
        rw [ZFSet.pair,ZFSet.mem_pair]
        by_cases hz : z ∈ W.U
        · exact e z hz
        refine iff_of_false (fun m => hz (World.down (h a) m)) ?_
        rintro (r|r)
        · exact hz (r.symm ▸ W.singleton (h i))
        · exact hz (r.symm ▸ W.two (h i) (h j))
      · intro e z _
        rw [e,ZFSet.pair,ZFSet.mem_pair])

def edge (a i j : Fin n) : Test n :=
  (ex (both (mem 0 a.succ) (pair 0 i.succ j.succ))).read
    (fun _ ρ => (ρ i).pair (ρ j) ∈ ρ a) (by
      intro W ρ h
      change (∃ z ∈ W.U, z ∈ ρ a ∧ z = (ρ i).pair (ρ j)) ↔ _
      exact ⟨fun ⟨z,_,m,e⟩ => e ▸ m,fun m => ⟨_,World.down (h a) m,m,rfl⟩⟩)

end Test

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
