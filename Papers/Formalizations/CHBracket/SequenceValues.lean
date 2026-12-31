import Formalizations.CHBracket.SequenceNames
import Formalizations.CHBracket.FactorValues

/-!
# Reading a decreasing sequence through a common earlier part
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
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing
namespace Transition
variable {J₀ : Transition S γ B R D V}
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀
open Protected
variable {a' b' c' d' e' f' g' s' t' p' q' r' x' y' z' : S.Domain}
local notation "ez" => preserves_zfc_l J₀.start.order J₀.z
variable {Q₀ T₀ F₀ : (J₀.extension U₀).Domain}
variable {gen : Generic_d S B R B U₀}

namespace Read
variable (d₀ : J₀.Read F gen F₀)
include d₀

theorem at_index (hi : Entry_d S i p F) (f : J₀.Cell x s p) {a : (Ext).Domain}
    (v : Qval_d S B R B U₀ s a) : Entry_d Ext (J₀.lift gen i) a F₀ :=
  (d₀.eval _ _).mpr ⟨i,p,x,s,hi,f,rfl,v⟩

theorem valued (l : J₀.BelowRows w F y) (gy : U₀ y) (hi : Entry_d S i p F)
    (f : J₀.Cell x s p) : U₀ x ∧ ∃ a, Qval_d S B R B U₀ s a ∧
      Entry_d Ext (J₀.lift gen i) a F₀ := by
  obtain ⟨a,v⟩ := name_value_l (R := R) (z := B) (U := U₀) f.name
  exact ⟨gen.upward _ _ gy f.pre (l.below _ _ _ _ hi f),a,v,d₀.at_index hi f v⟩

theorem sequence (l : J₀.BelowRows w F y) (gy : U₀ y)
    (vQ : Qval_d S B R B U₀ J₀.A Q₀) :
    (Ext).IsSetFunctionFromTo (pairing (ez gen)) F₀ (J₀.lift gen w) Q₀ := by
  have members a (ha : (Ext).mem a (J₀.lift gen w)) :
      ∃ b, (Ext).mem b Q₀ ∧ Entry_d Ext a b F₀ := by
    obtain ⟨i,hi,rfl⟩ := (J₀.full gen _ _).mp ha
    obtain ⟨p,hp,e⟩ := l.fn.2.2 _ hi
    obtain ⟨x,s,f⟩ := J₀.read hp
    obtain ⟨gx,b,v,h⟩ := d₀.valued l gy e f
    exact ⟨b,f.member gen gx vQ v,h⟩
  refine ⟨⟨d₀.pairs,?_⟩,?_,members⟩
  · intro a b c e k
    obtain ⟨i,p,x,s,ip,f,hi,vs⟩ := (d₀.eval _ _).mp e
    obtain ⟨j,q,z,t,jq,g,hj,vt⟩ := (d₀.eval _ _).mp k
    obtain rfl := J₀.lift_inj gen (hi.trans hj.symm)
    obtain rfl := l.fn.1.2 _ _ _ ip jq
    obtain rfl := (f.unique g).2
    exact qval_unique_l vs vt
  intro a
  constructor
  · intro ha
    obtain ⟨b,_,k⟩ := members a ha
    exact ⟨b,k⟩
  rintro ⟨b,k⟩
  obtain ⟨i,p,x,s,ip,_,hi,_⟩ := (d₀.eval _ _).mp k
  exact (J₀.full gen _ _).mpr ⟨i,l.fn.input_mem_of_pairMember ip,hi⟩

theorem descending (l : J₀.BelowRows w F y) (gy : U₀ y)
    (vT : Qval_d S B R B U₀ J₀.T T₀) {a b c k : (Ext).Domain}
    (ab : (Ext).mem a b) (e : Entry_d Ext a c F₀) (h : Entry_d Ext b k F₀) :
    Entry_d Ext k c T₀ := by
  obtain ⟨i,p,x,s,ip,f,rfl,vs⟩ := (d₀.eval _ _).mp e
  obtain ⟨j,q,z,t,jq,g,rfl,vt⟩ := (d₀.eval _ _).mp h
  have ij := (image_member_l _ (J₀.lift_inj gen) (J₀.full gen)).mp ab
  exact g.le f (l.desc _ _ _ _ ij ip jq) gen
    (gen.upward _ _ gy g.pre (l.below _ _ _ _ jq g)) vT vt vs

theorem chain (l : J₀.BelowRows w F y) (gy : U₀ y)
    (vQ : Qval_d S B R B U₀ J₀.A Q₀) (vT : Qval_d S B R B U₀ J₀.T T₀) :
    YesMetaZFC.Model.Forcing.Internal.Chain_d (pairing (ez gen)) Q₀ T₀ Q₀ (J₀.lift gen w) F₀ := by
  have k := ZF.modelsKP (ZFC.models_zf_l (ez gen))
  have f := d₀.sequence l gy vQ
  exact ⟨f,fun _ _ e h => KP.mem_irrefl_d k _ (h ▸ f.output_mem_of_pairMember e),
    fun _ _ _ _ s e h => d₀.descending l gy vT s.predecessor_mem e h⟩

end Read
end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
