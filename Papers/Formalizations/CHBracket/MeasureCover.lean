import Formalizations.CHBracket.RelativeTables
import Formalizations.CHBracket.RowCardinality

/-!
# A common ground measure set for a small family

The padding lemma works for an empty family as well. We use it once in
the extension, and again in the ground after applying the chain bound.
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

include Z in
theoremₛ pad {b} (v : S.mem b B) (s : S.MemberSubset A B)
    (small : S.CardinalLessOrEqual pairs A X) :
    ∃ G, Fn0_d X B G ∧ ∀ a, S.mem a A → ∃ i, S.mem i X ∧ Rd_entry_d i a G := by
  obtain ⟨F,f⟩ := small
  obtain ⟨D,d⟩ := KP.kprod_exists_l kp X B
  obtainₛ G, g := ⟪p ∈ D | ∃ i y, kpair0_sat_l(p,i,y) ∧
    (Rd_entry_d(y,i,F) ∨ (¬ ∃ z, Rd_entry_d(z,i,F)) ∧ y = b)⟫
  have t : Table X B G (fun i y => Rd_entry_d y i F ∨
      (¬ ∃ z, Rd_entry_d z i F) ∧ y = b) := cut_table kp d g
  refine ⟨G,t.graph ?_ ?_,?_⟩
  · intro i m
    by_cases h : ∃ z, Rd_entry_d z i F
    · obtain ⟨z,l⟩ := h
      exact ⟨z,s _ (f.1.input_mem_of_pairMember l),.inl l⟩
    exact ⟨_,v,.inr ⟨h,rfl⟩⟩
  · rintro i m y _ z _ (u|⟨n,rfl⟩) (w|⟨o,rfl⟩)
    · exact f.2 _ _ _ u w
    · exact (o ⟨_,u⟩).elim
    · exact (n ⟨_,w⟩).elim
    rfl
  intro a m
  obtain ⟨i,j,h⟩ := f.1.2.2 a m
  exact ⟨_,j,(t.2 _ _).mpr ⟨j,s _ m,.inl h⟩⟩

theorem meet_family (W : Frame (S := S) κ) (closed : Short_d S W.U κ)
    (s : S.MemberSubset A W.D) (sm : SmallSet_d (pairing W.zfc) κ A) :
    ∃ L, S.mem L W.D ∧ ∀ H, S.mem H A → S.MemberSubset L H := by
  obtain ⟨i,m,k⟩ := sm
  obtain ⟨G,g,c⟩ := pad W.zfc W.ultrafilter.1 s k
  let src : Source (S := S) κ := ⟨W,closed⟩
  obtain ⟨L,l,a⟩ := src.meet m g
  refine ⟨L,l,fun H h x e => ?_⟩
  obtain ⟨j,u,w⟩ := c H h
  exact ((a x).mp e).2 j u H w

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
