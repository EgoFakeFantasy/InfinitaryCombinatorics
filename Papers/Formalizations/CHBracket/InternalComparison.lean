import Formalizations.CHBracket.InternalRead

/-!
# The quotient extension is isomorphic to the ordinary generic extension

The isomorphism sends the class of a name to its recursively computed
set value. In particular no well-foundedness assumption on a separate
quotient has to be added to the statement of genericity.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
open YesMetaZFC.Model.Forcing.Internal
variable {G N : TransitiveModel}


namespace Poset

variable {Q : Poset G} {g : 𝕍} (zf : G.model.Models ZF) (gen : IsGeneric Q g)
include zf gen

theorem mem_value {t u : G.model.Domain} {x y : Q.points g}
    (h : Q.represents g t x) (k : Q.represents g u y) :
    value g t.val ∈ value g u.val ↔ x ∈ y := by
  constructor
  · intro m
    obtain ⟨s,_,e,w,n,l⟩ := child_value zf gen k m
    exact (same_value zf gen l h).mp e ▸ n
  intro m
  obtain ⟨s,_,v,l⟩ := member_name zf gen k m
  rw [(same_value zf gen h l).mpr rfl]
  exact v

theorem comparison
    (range : ∀ z : 𝕍, z ∈ N.V ↔ ∃ t ∈ G.V, IsName Q.P t ∧ value g t = z) :
    Nonempty (MembershipIso (extension_l G.model zf Q.carrier Q.relation Q.carrier
      (holds G g)) N.model) := by
  choose a na ha using fun x : Q.points g => value_name_l x
  let f (x : Q.points g) : N.model.Domain :=
    ⟨value g (a x).val,(range _).mpr ⟨_,(a x).property,(Q.name_iff zf _).mp (na x),rfl⟩⟩
  have inj : Function.Injective f :=
    fun x y e => (same_value zf gen (ha x) (ha y)).mp (congrArg Subtype.val e)
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨t,m,w,e⟩ := (range _).mp z.property
    obtain ⟨x,hx⟩ := name_value_l (R := Q.relation) (z := Q.carrier) (U := holds G g)
      ((Q.name_iff zf ⟨t,m⟩).mpr w)
    exact ⟨x,Subtype.ext (((same_value zf gen (ha x) hx).mpr rfl).trans e)⟩
  exact ⟨⟨Equiv.ofBijective f ⟨inj,onto⟩,fun x y =>
    (mem_value zf gen (ha x) (ha y)).symm⟩⟩

end Poset

theorem transfer {M L : Structure.{1}} (e : MembershipIso M L) (t : Sentence) :
    M.SatisfiesSentence t ↔ L.SatisfiesSentence t := by
  let a := M.nonempty.some
  rw [Object.at_env t a,Object.at_env t (e.f a)]
  have h := e.holds t.formula (⟨Fin.elim0,fun _ => a⟩ : Env M 0)
  convert h using 2
  exact congrArg₂ Env.mk (Subsingleton.elim _ _) rfl

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
