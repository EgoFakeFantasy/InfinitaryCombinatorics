import RandomSingle

/-! Miller and Laver forcing satisfy the same internal preservation criterion. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D
local_alias "playSeq" => Play pairs w S A T B R Q N I V o σ X H U p z
local_alias "fused" => Miller.Fusion M S H q
local_alias "schedule" => M.IsSetInjectionFromTo pairs σ N w
local_alias "prepared" => Ready M w S A T Q N

theoremₛ miller_step (hw : M.IsOmega w) (m : aux) :
    Single_d pairs w B R := single Z hw m (miller Z m)

theoremₛ laver_step (hw : M.IsOmega w) (pos : order) : Single_d pairs w A T := by
  obtain_dep ⟨B,R,m⟩ := Laver.auxiliary Z hw pos
  exact single Z hw m (laver Z hw m pos)

variable (I : kpair_convention_l.Interpretation M) (L : BinarySchema 1) in
set_predicate TreeLaw_d / treeLaw_m () bound in M using I, L :=
  ⟪∀ w A T S, Formula.satisfies_isOmega_iff(w) →
    (Miller.poset_sat_l(w,A,T,S) ∨ TreeFactor.treeOrder_sat_l(w,A,T,S)) →
    single_sat_l(w,A,T)⟫

noncomputable def treeLaw : Sentence :=
  ⟨treeLaw_m Laver.test,treeLaw_m_freeClosed Laver.test⟩

theoremₛ realizes_treeLaw : TreeLaw_d pairs Laver.test := by
  intro w A T S hw kind
  exact kind.elim (miller_step Z hw) (laver_step Z hw)

/-- Both forcings satisfy the sequence version of the random-point
master theorem in the original object theory. -/
theoremₛ derives_treeLaw : Derives ZFC treeLaw := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (treeLaw_sat_l (pairing z) Laver.test z.1
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realizes_treeLaw z)

end RandomTree
end InfinitaryCombinatorics.CountableSupport
