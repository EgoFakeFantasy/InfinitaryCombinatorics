import Formalizations.CHBracket.CutBackward
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import Formalizations.CHBracket.OrdinalCodes

/-!
# Finite assignment trees

A strict increase of cuts along extensions gives well-foundedness
in the reverse direction, by taking the largest cut in a nonempty
subfamily. This applies to all internal finite trees.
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

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
variable {B R L I N E K A F G U V W X D Y : S.Domain}

namespace Backward

include Z

theoremₛ finite_branching (fin : Finite_d pairs w N) : Branching S Z w N E := by
  intro x _
  obtainₛ Y, t := ⟪y ∈ N | rd_entry0_sat_l(x,y,E)⟫
  exact ⟨Y,ZF.finite_subset_l pairs zf fin (fun _ m => ((t _).mp m).1),t⟩

theoremₛ finite_founded (hw : S.IsOmega w) (fin : Finite_d pairs w N)
    {α} (o : S.IsOrdinal α) (s : S.MemberSubset J α)
    (f : Fn0_d N J I)
    (r : ∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d y j I → S.mem i j) :
    Founded S N E := by
  intro X sub ne
  obtain ⟨G,g,t⟩ := restrict_map Z (fn0_function_l kp f) sub
  obtain ⟨Y,v⟩ := ZF.exists_range_of_setFunction zf pairs g.1 g.2.1
  have fn : S.IsSetFunctionFromTo pairs G X Y := by
    refine ⟨g.1,g.2.1,fun x h => ?_⟩
    obtain ⟨i,_,p⟩ := g.2.2 _ h
    exact ⟨_,(v _).mpr ⟨x,p⟩,p⟩
  have size := ZF.finite_image_l pairs zf hw (ZF.finite_subset_l pairs zf fin sub) fn (by
    intro i m
    obtain ⟨x,p⟩ := (v _).mp m
    exact ⟨x,((t.2 _ _).mp p).1,p⟩)
  have b : S.MemberSubset Y α := by
    intro i m
    obtain ⟨_,p⟩ := (v _).mp m
    exact s _ (g.output_mem_of_pairMember p)
  obtain ⟨x,h⟩ := ne
  obtain ⟨i,m,_⟩ := fn.2.2 x h
  obtain ⟨j,k,l⟩ := ZF.finite_max_l pairs zf hw o size b ⟨i,m⟩
  obtain ⟨a,p⟩ := (v _).mp k
  obtain ⟨n,d⟩ := (t.2 _ _).mp p
  refine ⟨a,n,fun y u e => ?_⟩
  obtain ⟨z,hz,q⟩ := fn.2.2 _ u
  have jz := r _ _ _ _ e d ((t.2 _ _).mp q).2
  rcases l z hz with zj|rfl
  · exact KP.mem_irrefl_d kp j ((o.mem (b _ k)).transitive _ zj _ jz)
  exact KP.mem_irrefl_d kp _ jz

end Backward
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
