import Formalizations.CHBracket.IndexRows
import Formalizations.CHBracket.ColumnSeparation

/-!
# One diagonal for the conflicts of all pairs of columns

Code the two labels and the deciding root by three ordinals.
For each accepted test, every sufficiently late point of the
diagonal avoids the corresponding conflict.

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

namespace Cuts
variable {w κ : S.Domain}
open Palette
open TransitiveModel

namespace Reflection
set_predicate Clear_d / clear_m (B R X z i) in S :=
  ⟪∃ g p r s, kpair0_sat_l(z,g,p) ∧ kpair0_sat_l(p,r,s) ∧
    ¬ Overlap_d(B,R,X,g,i,r,s)⟫

theorem clear_iff {B R X z i g p r s : S.Domain}
    (a : KPair_d S z g p) (b : KPair_d S p r s) :
    Clear_d (S := S) B R X z i ↔ ¬ Overlap_d (S := S) B R X g i r s := by
  refine ⟨?_,fun h => ⟨_,_,_,_,a,b,h⟩⟩
  rintro ⟨g',p',r',s',k,l,u⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S a k
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S b l
  exact u
end Reflection

theorem TransitiveModel.overlap (M : TransitiveModel S)
    (B R X g i r s : M.X.Domain) :
    Reflection.Overlap_d (S := M.X) B R X g i r s ↔
      Reflection.Overlap_d (S := S) B.val R.val X.val g.val i.val r.val s.val := by
  let ρ : Env M.X 7 := ⟨![B,R,X,g,i,r,s],fun _ => B⟩
  exact (Reflection.overlap_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6)).symm.trans
      ((M.delta (Reflection.overlap_delta ..) ρ).trans
        (Reflection.overlap_sat_l M.z.1 _ _ _ _ _ _ _ _))

namespace Lifted
open Cuts.Reflection
variable (T : Lifted S κ w) (X : T.M₀.X.Domain)

def ClearRows (L : S.Domain) :=
  ∀ g r s, T.ground.Has g → S.mem r κ → S.mem s κ →
    T.W.single.Big (fun i => ¬ Overlap_d (S := S) T.ground.B T.ground.R X.val g i r s) →
      Eventually (κ := κ) L
        (fun i => ¬ Overlap_d (S := S) T.ground.B T.ground.R X.val g i r s)

theorem clear_rows : ∃ L, S.mem L T.W.D ∧ T.ClearRows X L := by
  have a := T.M₀.list_self T.W.mem
  have h := a.product (a.product a T.W.mem T.W.start) T.W.mem T.W.start
  let ρ : Env T.M₀.X 3 := ⟨![T.B,T.R,X],fun _ => T.B⟩
  let φ : BinarySchema 3 := { code := closedₛ clear_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  obtain ⟨L,l,e⟩ := T.source_tests h φ ρ
  refine ⟨_,l,fun g r s m n b => ?_⟩
  let u : T.M₀.X.Domain := ⟨_,T.W.small (T.ground.small m)⟩
  let v : T.M₀.X.Domain := ⟨_,T.W.small n⟩
  let q : T.M₀.X.Domain := ⟨_,T.W.small b⟩
  obtain ⟨p,j⟩ := (kp_pair_l T.W.base).total v q
  obtain ⟨z,t⟩ := (kp_pair_l T.W.base).total u p
  apply e z ⟨_,T.ground.small m,_,⟨_,n,_,b,image_kpair_l T.M₀.val T.M₀.full j⟩,
    image_kpair_l T.M₀.val T.M₀.full t⟩
  intro y _
  have read : φ.denote ρ z y ↔ Clear_d (S := T.M₀.X) T.B T.R X z y :=
    readₛ clear_sat_l T.M₀.ext ((ρ.push z).push y) (.bound 2) (.bound 3)
      (.bound 4) (.bound 1) .newest
  exact read.trans ((clear_iff t j).trans
    (not_congr (T.M₀.overlap T.B T.R X u y v q)))

end Lifted

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
