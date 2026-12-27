import Formalizations.CHBracket.AlternatingCollapse

/-!
# Dense sets for the collapse

A generic coded in a later model is only a predicate over the prefix.
Use separation in the prefix to supply the two families of dense sets.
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

variable {ω X Y Q R : S.Domain} {G : S.Domain → Prop}
include Z

theoremₛ inputs (hw : S.IsOmega ω) (pos : Coll_spec_d pairs ω X Y Q R)
    (gen : Generic_d S Q R Q G) (ny : ∃ y, S.mem y Y) {a} (ha : S.mem a X) :
    ∃ p, G p ∧ ∃ c, Entry_d S a c p := by
  obtainₛ A, read := ⟪r ∈ Q | ∃ b, entry_sat_l(a,b,r)⟫
  obtain ⟨r,hr⟩ := gen.inhabited
  suffices Dense_d S Q R Q (fun p => S.mem p A) r by
    obtain ⟨p,hp,u⟩ := gen.meets r hr A this
    exact ⟨p,hp,((read p).mp u).2⟩
  intro p hp
  by_cases e : ∃ b, Entry_d S a b p
  · exact ⟨p,⟨hp.1,hp.2.1,(pos.2.2 p p).mpr ⟨hp.1,hp.1,fun _ t => t⟩⟩,
      (read p).mpr ⟨hp.1,e⟩⟩
  obtain ⟨b,hb⟩ := ny
  obtain ⟨q,u,le,h⟩ := coll_extend_l pairs zf hw ((pos.1 p).mp hp.1) ha hb e
  have hq := (pos.1 q).mpr u
  exact ⟨q,⟨hq,fun eq => KP.mem_irrefl_d kp Q (eq ▸ hq),
    (pos.2.2 q p).mpr ⟨hq,hp.1,le⟩⟩,(read q).mpr ⟨hq,b,h⟩⟩

theoremₛ outputs (hw : S.IsOmega ω) (pos : Coll_spec_d pairs ω X Y Q R)
    (gen : Generic_d S Q R Q G) (large : ¬ S.CardinalLessOrEqual pairs X ω)
    {c} (hc : S.mem c Y) : ∃ p, G p ∧ ∃ a, Entry_d S a c p := by
  obtainₛ A, read := ⟪r ∈ Q | ∃ b, entry_sat_l(b,c,r)⟫
  obtain ⟨r,hr⟩ := gen.inhabited
  suffices Dense_d S Q R Q (fun p => S.mem p A) r by
    obtain ⟨p,hp,u⟩ := gen.meets r hr A this
    exact ⟨p,hp,((read p).mp u).2⟩
  intro p hp
  have cp := (pos.1 p).mp hp.1
  obtain ⟨a,ha,n⟩ := coll_fresh_l pairs zf cp large
  obtain ⟨q,u,le,h⟩ := coll_extend_l pairs zf hw cp ha hc n
  have hq := (pos.1 q).mpr u
  exact ⟨q,⟨hq,fun eq => KP.mem_irrefl_d kp Q (eq ▸ hq),
    (pos.2.2 q p).mpr ⟨hq,hp.1,le⟩⟩,(read q).mpr ⟨hq,a,h⟩⟩

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
