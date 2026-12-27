import Formalizations.CHBracket.EmbeddingTests

/-!
# The derived ultrafilter is a ground set

Take exactly the subsets in the source whose images contain the
critical point. Elementary transfer suffices for all filter laws.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Embeddings
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D V J w A B a b c d e g h i j k m n p q r s t x y z : S.Domain}

namespace Arrow
variable (W : Arrow (S := S) κ)

def Derived (D : S.Domain) :=
  ∀ A, S.mem A D ↔ S.mem A W.U ∧ S.MemberSubset A κ ∧
    ∃ b, Rd_entry_d A b W.J ∧ S.mem κ b

theorem derived : ∃ D, W.Derived D := by
  have zf := ZFC.models_zf_l W.zfc
  let U := W.U
  let J := W.J
  obtainₛ D, d := ⟪A ∈ U | A ⊆ κ ∧ ∃ b, rd_entry0_sat_l(A,b,J) ∧ κ ∈ b⟫
  exact ⟨D,d⟩

theorem subset (x y : W.X.Domain) :
    S.MemberSubset x.val y.val ↔ W.X.MemberSubset x y := by
  refine ⟨fun h i u => h _ u,fun h i u => ?_⟩
  exact h ⟨i,W.tr _ x.property _ u⟩ u

theorem large (d : W.Derived D) (x : W.X.Domain) :
    S.mem x.val D ↔ W.X.MemberSubset x W.K ∧ W.Y.mem W.seed (W.j x) := by
  rw [d]
  constructor
  · rintro ⟨_,m,b,f,t⟩
    refine ⟨(W.subset _ _).mp m,?_⟩
    change S.mem κ (W.j x).val
    rwa [W.coded.read W.outer x f]
  exact fun ⟨m,t⟩ => ⟨x.property,(W.subset _ _).mpr m,_,W.coded.2 x,t⟩

theorem internal (d : W.Derived D) : Internal_d S κ W.U D :=
  fun x u => ⟨((d x).mp u).1,((d x).mp u).2.1⟩

theorem filter (d : W.Derived D) : Filter_d S κ W.U D := by
  have inside := W.internal d
  refine ⟨(W.large d W.K).mpr ⟨fun _ => id,W.critical⟩,?_,?_,?_,?_,?_⟩
  · intro A h
    let a : W.X.Domain := ⟨A,(inside _ h).1⟩
    by_contra! no
    have empty : Empty_d W.X a := fun x m => no _ m m
    exact (W.empty a).mp empty W.seed ((W.large d a).mp h).2
  · intro A h B u t v
    let a : W.X.Domain := ⟨A,(inside _ h).1⟩
    let b : W.X.Domain := ⟨B,u⟩
    exact (W.large d b).mpr ⟨(W.subset b W.K).mp t,(W.sub a b).mp ((W.subset a b).mp v)
      W.seed ((W.large d a).mp h).2⟩
  · intro A h B u
    let a : W.X.Domain := ⟨A,(inside _ h).1⟩
    let b : W.X.Domain := ⟨B,(inside _ u).1⟩
    obtain ⟨c,t⟩ := KP.intersection_exists_d W.kp a b
    have f := (W.large d a).mp h
    refine ⟨c.val,(W.large d c).mpr ⟨fun x m => f.1 x ((t x).mp m).1,
      ((W.inter a b c).mp t W.seed).mpr ⟨f.2,((W.large d b).mp u).2⟩⟩,fun x => ⟨?_,?_⟩⟩
    · intro m
      exact (t ⟨x,W.tr _ c.property _ m⟩).mp m
    exact fun m => (t ⟨x,W.tr _ a.property _ m.1⟩).mpr m
  · intro A h sub
    by_cases e : S.mem A D
    · exact .inl e
    let a : W.X.Domain := ⟨A,h⟩
    have no : ¬ W.Y.mem W.seed (W.j a) :=
      fun m => e ((W.large d a).mpr ⟨(W.subset a W.K).mp sub,m⟩)
    obtain ⟨b,t⟩ := KP.difference_exists_d W.kp a W.K
    refine .inr ⟨b.val,(W.large d b).mpr ⟨fun x u => ((t x).mp u).1,
      ((W.diff W.K a b).mp t W.seed).mpr ⟨W.critical,no⟩⟩,fun x => ⟨?_,?_⟩⟩
    · intro m
      exact (t ⟨x,W.tr _ b.property _ m⟩).mp m
    exact fun m => (t (W.small m.1)).mpr m
  intro i hi A h single
  let a : W.X.Domain := ⟨A,(inside _ h).1⟩
  have l : Single_d W.X a (W.small hi) := by
    intro b
    exact (single b.val).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  have eq := ((W.single _ _).mp l W.seed).mp ((W.large d a).mp h).2
  have k : κ = i := (congrArg Subtype.val eq).trans (W.fixed hi)
  exact KP.mem_irrefl_d W.outer κ (k.symm ▸ hi)

end Arrow

end Embeddings
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
