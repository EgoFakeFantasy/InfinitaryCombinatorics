import Formalizations.CHBracket.PositiveZFC
import YesMetaZFC.Model.Forcing.Boolean.Trivial

/-!
# A neutral second step and restriction to a condition

When the index set is empty, the Cohen poset has exactly one
condition. Composing with that step below p gives a ground order
whose every generic extension satisfies every sentence forced at p.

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
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U W I D L T E Y₀ X₀ : S.Domain}


include Z in
theorem empty_order (empty : ∀ x, ¬ S.mem x J) (spec : Cohen_spec_d (pairing Z) J B R) :
    ∃ p, S.mem p B ∧ ∀ q, S.mem q B → q = p := by
  obtain ⟨w,o,l,Y,X,hw,ho,_,_,prod,fn,_⟩ := spec
  refine ⟨o,(fn _).mpr (ZF.fn_empty_l (pairing Z) (ZFC.models_zf_l Z) hw ho),fun q a =>
    Z.1.eq_of_same_members q o fun t => iff_of_false (fun m => ?_) (ho t)⟩
  obtain ⟨⟨f,g⟩,_⟩ := (fn q).mp a
  obtain ⟨x,y,u⟩ := f.1 t m
  obtain ⟨i,h,_⟩ := (prod x).mp (g x y ⟨t,u,m⟩).1
  exact empty i h

include Z in
theorem empty_step (empty : ∀ x, ¬ S.mem x J) (spec : Cohen_spec_d (pairing Z) J B R)
    {g : S.Domain → Prop} (gen : Generic_d S B R B g) (t : Sentence) :
    S.SatisfiesSentence t ↔
      (extension_l S (ZFC.models_zf_l Z) B R B g).SatisfiesSentence t := by
  obtain ⟨p,_,only⟩ := empty_order Z empty spec
  obtain ⟨_,_,O,_⟩ := cohen_spec_forcing_l S Z spec
  obtain ⟨a,u⟩ := gen.inhabited
  obtain rfl := only a (gen.proper a u).1
  have eq : g = (· = a) := by
    funext q
    exact propext ⟨fun h => only q (gen.proper _ h).1,fun e => e.symm ▸ u⟩
  subst g
  have z := ZFC.models_zf_l Z
  obtain ⟨e,chk,full,inj⟩ := check_map_l O z gen (show a = a from rfl)
  have onto := trivial_check_onto_l O z gen e chk full
  apply transport (α := S.Domain) (f := fun _ _ => True) (g := fun _ _ => True) _ t
  exact ⟨e,fun _ _ => (image_member_l e inj full).symm,inj,onto,fun _ _ => Iff.rfl⟩

include Z in
theorem below_condition (count : Enumerated S) (O : Cond_order_d S B R B)
    (hp : S.mem p B) {t : Sentence} (h : ForcesAt S t B R p) :
    S.SatisfiesSentence (forceable t) := by
  have a := ZFC.models_zf_l Z
  obtain ⟨_,hw⟩ := ZF.exists_omega a
  obtain ⟨o,empty,_⟩ := hw.1.1
  obtain ⟨C,D,⟨r⟩⟩ := step Z O hp o
  refine (forceable_iff _ Z.1).mpr ⟨C,D,witness_of_all Z count r.result r.ne ?_⟩
  intro V gen
  obtain ⟨g,gp,n,e,_,full,_,Q,L,H,spec,k,iso⟩ := r.factor gen
  have nil (x) (u : x ∈ e o) : False := by
    obtain ⟨y,v,_⟩ := (full o x).mp u
    exact empty y v
  apply (transport iso t).mpr
  exact (empty_step n nil spec k t).mp ((CountableModels.SetForcing.truth a O g t).mp ⟨_,gp,h⟩)

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
