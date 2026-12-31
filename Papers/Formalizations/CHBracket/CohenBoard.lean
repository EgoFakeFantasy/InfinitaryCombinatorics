import YesMetaZFC.SetTheory.Pmax.Prep.MAContinuumUpper
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace
import YesMetaZFC.Model.Forcing.Applications.Cohen.TwoStep
import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import YesMetaZFC.Model.Forcing.Ground.FiniteSetImage
import Formalizations.CHBracket.RelativeBound
import Formalizations.CHBracket.AlternatingRule

/-!
# Cohen conditions indexed by pairs of ordinals

The index set is the full square, although only its increasing pairs
will be read. All cardinal arithmetic takes place in the ground model.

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

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U V W I D L T E Y₀ X₀ : S.Domain}


include Z in
theorem first_number (h : FirstUncountable_d (pairing Z) w k) :
    S.IsHartogsNumber (pairing Z) k w := by
  have z := ZFC.models_zf_l Z
  refine ⟨h.1.1,fun i oi => ⟨h.2.2 i,fun le => ?_⟩⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oi h.1.1 with rfl | t | t
  · exact (h.2.1 le).elim
  · exact t
  exact (h.2.1 (le_comp z (ZF.exists_inclusionInjection z _ (oi.transitive _ t)) le)).elim

include Z in
theorem next_number (h : NextCard_d (pairing Z) k c) :
    S.IsCardinalSuccessor (pairing Z) c k := by
  have z := ZFC.models_zf_l Z
  refine ⟨h.1,h.2.1,fun i oi t => ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) h.1.1 oi.1 with rfl | u | u
  · exact Or.inl rfl
  · exact Or.inr u
  exact (ZF.cardinal_not_le_member_l (pairing Z) z oi t (h.2.2 i u)).elim

structure Board (S : Structure.{1}) (w k c J B R : S.Domain) where
  z : S.Models ZFC
  hw : S.IsOmega w
  one : S.IsHartogsNumber (pairing z) k w
  two : S.IsCardinalSuccessor (pairing z) c k
  edges : S.IsCartesianProduct (pairing z) J c c
  o : S.Domain
  l : S.Domain
  X : S.Domain
  Y : S.Domain
  ho : ∀ v, ¬ S.mem v o
  hl : S.SuccessorOf l o
  bits : Pair_d S Y o l
  cols : S.IsCartesianProduct (pairing z) X J w
  fn : ∀ p, S.mem p B ↔ Fn_d (pairing z) w X Y p
  le : ∀ p q, Entry_d S p q R ↔ S.mem p B ∧ S.mem q B ∧ S.MemberSubset q p
  order : Cond_order_d S B R B
  ccc : Ccc_d S (pairing z) w B R B

include Z in
theorem board (a : Background_d (pairing Z) w k c P)
    (j : S.IsCartesianProduct (pairing Z) J c c)
    (h : Cohen_spec_d (pairing Z) J B R) : Nonempty (Board S w k c J B R) := by
  obtain ⟨v,hv,O,_,cc,_⟩ := cohen_spec_forcing_l S Z h
  obtain ⟨w',o,l,Y,X,hw',ho,hl,hy,hx,fn,_,le⟩ := h
  have e := a.1.eq_l Z.1 hv
  subst v
  have e := a.1.eq_l Z.1 hw'
  subst w'
  exact ⟨⟨Z,a.1,first_number Z a.2.1,next_number Z a.2.2.1,j,
    o,l,X,Y,ho,hl,hy,hx,fn,le,O,cc⟩⟩

namespace Board
variable (M : Board S w k c J B R)

theorem zero : S.mem M.o w := by
  obtain ⟨o,ho,u⟩ := M.hw.1.1
  have e := M.z.1.eq_of_same_members o M.o (fun v => iff_of_false (ho v) (M.ho v))
  exact e ▸ u

theorem unit : S.mem M.l w := by
  obtain ⟨l,hl,u⟩ := M.hw.1.2 _ M.zero
  have e := M.z.1.eq_of_same_members l M.l fun x => (hl x).trans (M.hl x).symm
  exact e ▸ u

theorem split : M.o ≠ M.l := fun e => M.ho M.o (e.symm ▸ M.hl.predecessor_mem)

theorem inf : S.IsInfiniteCardinal (pairing M.z) w c :=
  (succ_cardinal_inf_l (ZFC.models_zf_l M.z) (pairing M.z) M.hw M.one M.two).2.1

theorem size : S.CardinalLessOrEqual (pairing M.z) B c := by
  have z := ZFC.models_zf_l M.z
  let I := pairing M.z
  have idc : S.CardinalLessOrEqual I c c := ZF.exists_inclusionInjection z I (fun _ => id)
  have jj := ZF.infinite_product_l I z M.hw M.inf idc idc M.edges
  have xx := ZF.infinite_product_l I z M.hw M.inf jj M.inf.2 M.cols
  have yy : S.CardinalLessOrEqual I M.Y c := by
    apply le_comp z _ M.inf.2
    apply ZF.exists_inclusionInjection z I
    intro y h
    rcases (M.bits _).mp h with rfl | rfl
    · exact M.zero
    exact M.unit
  obtain ⟨T,t⟩ := KP.kprod_exists_l (ZF.modelsKP z) M.X M.Y
  have tt := ZF.infinite_product_l I z M.hw M.inf xx yy (W := T) t
  obtain ⟨D,d,b⟩ := ZF.finite_family_space_l I z M.hw M.inf tt
  apply le_comp z _ b
  apply ZF.exists_inclusionInjection z I
  intro p hp
  obtain ⟨⟨f,g⟩,u⟩ := (M.fn p).mp hp
  refine (d p).mpr ⟨fun v hv => ?_,u⟩
  obtain ⟨x,y,xy⟩ := f.1 v hv
  have a := g x y ⟨v,xy,hv⟩
  exact (t v).mpr ⟨x,a.1,y,a.2,xy⟩

end Board

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
