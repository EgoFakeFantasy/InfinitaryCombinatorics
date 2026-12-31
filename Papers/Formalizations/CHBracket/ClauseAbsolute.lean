import Formalizations.CHBracket.ClauseTests
import Formalizations.CHBracket.OrdinalEmbeddings

/-!
# Absoluteness of the clause table and the extracted columns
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
open Cuts.Reflection

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem clause_index (U B R I d Y F X C D : M.X.Domain) :
    Index_d (S := M.X) U B R I d Y F X C D ↔ Index_d (S := S) U.val B.val R.val I.val d.val Y.val F.val X.val C.val D.val := by
  let ρ : Env M.X 10 := ⟨![U,B,R,I,d,Y,F,X,C,D],fun _ => U⟩
  exact (index_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).symm.trans
    ((M.delta (index_delta ..) ρ).trans (index_sat_l M.z.1 _ _ _ _ _ _ _ _ _ _ _))

theorem column (U B X k F : M.X.Domain) :
    Cuts.Reflection.Column_d (S := M.X) U B X k F ↔ Cuts.Reflection.Column_d (S := S) U.val B.val X.val k.val F.val := by
  let ρ : Env M.X 5 := ⟨![U,B,X,k,F],fun _ => U⟩
  exact (Cuts.Reflection.column_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((M.delta (Cuts.Reflection.column_delta ..) ρ).trans (Cuts.Reflection.column_sat_l M.z.1 _ _ _ _ _ _))

theorem clause_option (F r k i a q : M.X.Domain) :
    Option_d (S := M.X) F r k i a q ↔ Option_d (S := S) F.val r.val k.val i.val a.val q.val := by
  let ρ : Env M.X 6 := ⟨![F,r,k,i,a,q],fun _ => F⟩
  exact (option_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((M.delta (option_delta ..) ρ).trans (option_sat_l M.z.1 _ _ _ _ _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem clause_index (U B R I d Y F X C D : M.X.Domain) :
    Index_d U.val B.val R.val I.val d.val Y.val F.val X.val C.val D.val ↔
      Index_d (e.map U).val (e.map B).val (e.map R).val (e.map I).val (e.map d).val (e.map Y).val (e.map F).val (e.map X).val (e.map C).val (e.map D).val := by
  let ρ : Env M.X 10 := ⟨![U,B,R,I,d,Y,F,X,C,D],fun _ => U⟩
  rw [← M.clause_index U B R I d Y F X C D,← N.clause_index (e.map U) (e.map B) (e.map R) (e.map I) (e.map d) (e.map Y) (e.map F) (e.map X) (e.map C) (e.map D)]
  exact (index_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).symm.trans
    ((e.transfer (index_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ρ).trans
      (index_sat_l N.ext _ _ _ _ _ _ _ _ _ _ _))

theorem column (U B X k F : M.X.Domain) :
    Cuts.Reflection.Column_d U.val B.val X.val k.val F.val ↔
      Cuts.Reflection.Column_d (e.map U).val (e.map B).val (e.map X).val (e.map k).val (e.map F).val := by
  let ρ : Env M.X 5 := ⟨![U,B,X,k,F],fun _ => U⟩
  rw [← M.column U B X k F,← N.column (e.map U) (e.map B) (e.map X) (e.map k) (e.map F)]
  exact (Cuts.Reflection.column_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((e.transfer (Cuts.Reflection.column_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).trans
      (Cuts.Reflection.column_sat_l N.ext _ _ _ _ _ _))

theorem clause_option (F r k i a q : M.X.Domain) :
    Option_d F.val r.val k.val i.val a.val q.val ↔
      Option_d (e.map F).val (e.map r).val (e.map k).val (e.map i).val (e.map a).val (e.map q).val := by
  let ρ : Env M.X 6 := ⟨![F,r,k,i,a,q],fun _ => F⟩
  rw [← M.clause_option F r k i a q,← N.clause_option (e.map F) (e.map r) (e.map k) (e.map i) (e.map a) (e.map q)]
  exact (option_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((e.transfer (option_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ).trans
      (option_sat_l N.ext _ _ _ _ _ _ _))

end Embedding
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
