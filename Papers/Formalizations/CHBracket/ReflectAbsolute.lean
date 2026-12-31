import Formalizations.CHBracket.ReflectTests
import Formalizations.CHBracket.OrdinalEmbeddings

/-!
# Absoluteness and elementarity for simultaneous failure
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

theorem failure (B R L X Y F A g : M.X.Domain) :
    Failure_d (S := M.X) B R L X Y F A g ↔ Failure_d (S := S) B.val R.val L.val X.val Y.val F.val A.val g.val := by
  let ρ : Env M.X 8 := ⟨![B,R,L,X,Y,F,A,g],fun _ => B⟩
  exact (failure_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((M.delta (failure_delta ..) ρ).trans (failure_sat_l M.z.1 _ _ _ _ _ _ _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem failure (B R L X Y F A g : M.X.Domain) :
    Failure_d B.val R.val L.val X.val Y.val F.val A.val g.val ↔
      Failure_d (e.map B).val (e.map R).val (e.map L).val (e.map X).val (e.map Y).val (e.map F).val (e.map A).val (e.map g).val := by
  let ρ : Env M.X 8 := ⟨![B,R,L,X,Y,F,A,g],fun _ => B⟩
  rw [← M.failure B R L X Y F A g,← N.failure (e.map B) (e.map R) (e.map L) (e.map X) (e.map Y) (e.map F) (e.map A) (e.map g)]
  exact (failure_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((e.transfer (failure_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) ρ).trans
      (failure_sat_l N.ext _ _ _ _ _ _ _ _ _))

end Embedding
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
