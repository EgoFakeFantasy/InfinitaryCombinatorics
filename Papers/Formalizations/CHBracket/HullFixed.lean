import Formalizations.CHBracket.HullChoice
import Formalizations.CHBracket.HullPairs

/-!
# The seven fixed axioms in the source

Transitivity handles foundation and extensionality. The witness to
infinity is the ambient ω. Pairing follows from short closure, and the
two remaining operations were included in the closure requests.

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

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T K G N X Y V W P C O
  a b c d e f g h i j k m n p q s t u v x y z η μ χ δ ν α β γ : S.Domain}

def FixedRequests (S : Structure.{1}) (X H N : S.Domain) :=
  Request X (fun x _ z => S.mem z H ∧ S.IsUnionOf z x) N ∧
  Request X (fun x _ z => S.mem z H ∧ Select_d (S := S) x z) N

namespace Slice
variable {M : Scale (S := S) κ} {L : Layer M} (Q : Slice L)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ

abbrev model := part S Q.U ⟨κ,Q.contains⟩

theorem ext : Extensional Q.model := by
  constructor
  exact fun _ _ h => Subtype.ext (M.zfc.1.eq_of_same_members _ _ ((same Q.tr _ _).mpr h))

theorem extensionality : Q.model.SatisfiesSentence Axioms.extensionality := by
  rw [Object.at_env _ Q.model.nonempty.some]
  simp only [Axioms.extensionality,Sentence.ofFormula,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq Q.ext,
    Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
  exact Q.ext.eq_of_same_members

theorem empty : Q.model.SatisfiesSentence Axioms.emptySet := by
  obtain ⟨o,h,t⟩ := M.hw.1.1
  rw [Object.at_env _ Q.model.nonempty.some,Axioms.satisfies_emptySet_iff]
  exact ⟨⟨o,Q.tr _ (Q.low _ M.lt) _ t⟩,fun x => h x.val⟩

theorem pairs : Q.model.SatisfiesSentence Axioms.pairing := by
  rw [Object.at_env _ Q.model.nonempty.some,Axioms.satisfies_pairing_iff]
  intro x y
  obtain ⟨p,t⟩ := KP.exists_pair M.kp x.val y.val
  have hp : S.mem p Q.U := by
    apply Q.close _ _ (M.pair_short t)
    intro a b
    exact ((t _).mp b).elim (fun d => d.symm ▸ x.property) (fun d => d.symm ▸ y.property)
  refine ⟨⟨p,hp⟩,fun v => (t _).trans ?_⟩
  have g (z : Q.model.Domain) : v.val = z.val ↔ Q.model.SameMembers v z :=
    ⟨fun h => (Subtype.ext h : v = z) ▸ (fun _ => Iff.rfl),
      fun h => congrArg Subtype.val (Q.ext.eq_of_same_members _ _ h)⟩
  exact or_congr (g x) (g y)

theorem infinity : Q.model.SatisfiesSentence Axioms.infinity := by
  rw [Object.at_env _ Q.model.nonempty.some,Axioms.satisfies_infinity_iff]
  have wm := Q.low _ M.lt
  obtain ⟨o,h,t⟩ := M.hw.1.1
  refine ⟨⟨M.ω,wm⟩,⟨⟨o,Q.tr _ wm _ t⟩,fun x => h x.val,t⟩,fun x m => ?_⟩
  obtain ⟨u,s,b⟩ := M.hw.1.2 _ m
  exact ⟨⟨u,Q.tr _ wm _ b⟩,fun y => (s _).trans (or_congr Iff.rfl (same Q.tr y x)),b⟩

theorem foundation : Q.model.SatisfiesSentence Axioms.foundation := by
  rw [Object.at_env _ Q.model.nonempty.some,Axioms.foundation_sat_iff_d]
  rintro x ⟨y,t⟩
  obtain ⟨m,a,b⟩ := KP.mem_minimal_exists_d M.kp (set := x.val) ⟨y.val,t⟩
  exact ⟨⟨m,Q.tr _ x.property _ a⟩,a,fun u => b u.val⟩

variable (r : FixedRequests S L.X L.H Q.N)
include r

theorem unions : Q.model.SatisfiesSentence Axioms.union := by
  rw [Object.at_env _ Q.model.nonempty.some,Axioms.satisfies_union_iff]
  intro A
  obtain ⟨B,b,c⟩ := L.joined (Q.her A.property)
  have m := Q.param A.property
  obtain ⟨D,d,t,u⟩ := r.1 _ m _ m ⟨B,L.inside _ b,b,c⟩
  refine ⟨⟨D,(Q.read _).mpr ⟨d,t⟩⟩,fun y => (u _).trans ?_⟩
  exact ⟨fun ⟨x,a,v⟩ => ⟨⟨x,Q.tr _ A.property _ a⟩,a,v⟩,fun ⟨x,a,v⟩ => ⟨x.val,a,v⟩⟩

theorem choice : Q.model.SatisfiesSentence Axioms.choice := by
  apply (choice_at Q.ext).mpr
  intro A h
  let pt x (t : S.mem x A.val) : Q.model.Domain := ⟨x,Q.tr _ A.property _ t⟩
  have g : DisjointFamily S A.val := by
    constructor
    · intro x m
      obtain ⟨y,d⟩ := h.1 (pt _ m) m
      exact ⟨y.val,d⟩
    rintro x m y n k ⟨z,a,b⟩
    exact h.2 (pt _ m) m (pt _ n) n (fun e => k (congrArg Subtype.val e))
      ⟨⟨z,Q.tr _ (pt _ m).property _ a⟩,a,b⟩
  obtain ⟨B,b,c⟩ := L.select (Q.her A.property) g
  have m := Q.param A.property
  obtain ⟨D,d,t,u⟩ := r.2 _ m _ m ⟨B,L.inside _ b,b,c⟩
  refine ⟨⟨D,(Q.read _).mpr ⟨d,t⟩⟩,fun x v => ?_⟩
  obtain ⟨y,a,i,j⟩ := u _ v
  exact ⟨⟨y,Q.tr _ x.property _ a⟩,a,i,fun z b c => Subtype.ext (j z.val b c)⟩

theorem live : Live S Q.U := by
  refine ⟨Q.tr,⟨κ,Q.contains⟩,?_⟩
  change Q.model.SatisfiesSentence fixed
  simp only [fixed,both_iff]
  exact ⟨Q.extensionality,Q.empty,Q.pairs,Q.unions r,Q.infinity,Q.foundation,Q.choice r⟩

end Slice

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
