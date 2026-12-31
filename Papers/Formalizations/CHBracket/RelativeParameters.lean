import Formalizations.CHBracket.RelativeCodeGraph
import Formalizations.CHBracket.GroundEntries
import Formalizations.CHBracket.RelativeCoding

/-!
# All parameters of hereditary size at most κ

Collapse the code inside the chosen source. Uniqueness of each value
of the collapse is applied in the surrounding model of ZFC.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

open YesMetaZFC.Model.Forcing.Internal

theorem Source.recover (W : Source (S := S) κ) {R}
    (m : S.mem R W.U) (h : Wf_rel_d κ R) {a x} (n : S.mem a κ) (t : Wc_value_d κ R a x) :
    S.mem x W.U := by
  let r : W.X.Domain := ⟨_,m⟩
  let i : W.X.Domain := ⟨_,W.small n⟩
  have y : Wf_rel_d W.K r := image_wf_reflect_l W.forget W.full h
  obtain ⟨b,f,g,v⟩ := wc_value_exists_l W.base W.separation y (show W.X.mem i W.K from n)
  have p := image_collapse_graph_l W.forget W.inj W.full (KP.exists_pair W.base) W.zfc.1 g
  have q : Wc_value_d κ R a b.val := ⟨_,p,(W.entry_iff _ _ _).mp v⟩
  exact wc_value_unique_l W.zfc.1 (ZF.separates_l W.zf) h q t ▸ b.property

section
variable (z : S.Models ZFC)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
include z

theorem cover (h : StrongAt_d S κ) {T} (tr : S.TransitiveSet T) (b : S.CardinalLessOrEqual J T κ) :
    ∃ W : Source (S := S) κ, S.MemberSubset T W.U := by
  have Z := ZFC.models_zf_l z
  obtain ⟨f,j⟩ := b
  obtain ⟨R,r,c⟩ := copy_relation Z f κ
  obtain ⟨W,u⟩ := relation_source z h r
  have wf := copy_wf Z j c
  refine ⟨W,fun x m => ?_⟩
  obtain ⟨i,v,t⟩ := j.1.2.2 _ m
  exact W.recover u wf v (copy_values Z j c tr _ _ t)

end

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Light_d / light_m (κ x) in S using I :=
  ⟪∃ T, Formula.satisfies_isTransitive_iff(T) ∧ x ∈ T ∧
    Formula.satisfies_cardinalLessOrEqual_iff(T,κ)⟫

end

theorem parameter (z : S.Models ZFC) (h : StrongAt_d S κ) {x}
    (p : Light_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) κ x) :
    ∃ W : Source (S := S) κ, S.mem x W.U := by
  obtain ⟨T,t,m,b⟩ := p
  obtain ⟨W,i⟩ := cover z h t b
  exact ⟨_,i _ m⟩

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
