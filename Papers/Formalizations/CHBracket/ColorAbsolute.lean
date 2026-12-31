import Formalizations.CHBracket.ColorNormalize
import Formalizations.CHBracket.CutAbsolute

/-!
# Bounded colour tests in the three models

A condition has its colour in E when decisions into E are dense
below it. Both lookup and the regularized test are absolute and
transport along each of the elementary maps.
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

set_predicate Shade_d / shade_m (B R A x y E p) in S :=
  ⟪∀ q ∈ B, rd_entry0_sat_l(q,p,R) →
    ∃ r ∈ B, rd_entry0_sat_l(r,q,R) ∧ ∃ a ∈ E, cell_sat_l(A,x,y,a,r)⟫

theorem shade_delta {n} (B R A x y E p : Term n) : (shade_m B R A x y E p).IsDelta0 :=
  .forallMem _ <| .imp (rd_entry0_delta_l ..) <| .existsMem _ <|
    .conj (rd_entry0_delta_l ..) (.existsMem _ (cell_delta ..))

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem cell (A x y a p : M.X.Domain) :
    Cell_d (S := M.X) A x y a p ↔ Cell_d (S := S) A.val x.val y.val a.val p.val := by
  let ρ : Env M.X 5 := ⟨![A,x,y,a,p],fun _ => A⟩
  exact (cell_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((M.delta (cell_delta ..) ρ).trans (cell_sat_l M.z.1 _ _ _ _ _ _))

theorem valid (k d B R A : M.X.Domain) :
    Valid_d (S := M.X) k d B R A ↔ Valid_d (S := S) k.val d.val B.val R.val A.val := by
  let ρ : Env M.X 5 := ⟨![k,d,B,R,A],fun _ => k⟩
  exact (valid_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((M.delta (valid_delta ..) ρ).trans (valid_sat_l M.z.1 _ _ _ _ _ _))

theorem shade (B R A x y E p : M.X.Domain) :
    Shade_d (S := M.X) B R A x y E p ↔ Shade_d (S := S) B.val R.val A.val x.val y.val E.val p.val := by
  let ρ : Env M.X 7 := ⟨![B,R,A,x,y,E,p],fun _ => B⟩
  exact (shade_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((M.delta (shade_delta ..) ρ).trans (shade_sat_l M.z.1 _ _ _ _ _ _ _ _))

theorem shade_in (B R A x y E : M.X.Domain) :
    ∃ V, S.mem V M.U ∧ ∀ p, S.mem p V ↔ S.mem p B.val ∧
      Shade_d (S := S) B.val R.val A.val x.val y.val E.val p := by
  have sep : Sep_schema_d M.X := M.separation
  have ext := M.ext
  obtainₛ V, v := ⟪p ∈ B | shade_sat_l(B,R,A,x,y,E,p)⟫ via sep
  refine ⟨V.val,V.property,M.separated (B := B) (V := V)
    (f := fun p => Shade_d (S := S) B.val R.val A.val x.val y.val E.val p) ?_⟩
  exact fun p => (v p).trans (and_congr_right (fun _ => M.shade B R A x y E p))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem cell (A x y a p : M.X.Domain) :
    Cell_d (S := S) A.val x.val y.val a.val p.val ↔
      Cell_d (S := S) (e.map A).val (e.map x).val (e.map y).val (e.map a).val (e.map p).val := by
  let ρ : Env M.X 5 := ⟨![A,x,y,a,p],fun _ => A⟩
  rw [← M.cell A x y a p,← N.cell (e.map A) (e.map x) (e.map y) (e.map a) (e.map p)]
  exact (cell_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((e.transfer (cell_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).trans
      (cell_sat_l N.ext _ _ _ _ _ _))

theorem valid (k d B R A : M.X.Domain) :
    Valid_d (S := S) k.val d.val B.val R.val A.val ↔
      Valid_d (S := S) (e.map k).val (e.map d).val (e.map B).val (e.map R).val (e.map A).val := by
  let ρ : Env M.X 5 := ⟨![k,d,B,R,A],fun _ => k⟩
  rw [← M.valid k d B R A,← N.valid (e.map k) (e.map d) (e.map B) (e.map R) (e.map A)]
  exact (valid_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((e.transfer (valid_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).trans
      (valid_sat_l N.ext _ _ _ _ _ _))

theorem shade (B R A x y E p : M.X.Domain) :
    Shade_d (S := S) B.val R.val A.val x.val y.val E.val p.val ↔
      Shade_d (S := S) (e.map B).val (e.map R).val (e.map A).val (e.map x).val (e.map y).val (e.map E).val (e.map p).val := by
  let ρ : Env M.X 7 := ⟨![B,R,A,x,y,E,p],fun _ => B⟩
  rw [← M.shade B R A x y E p,← N.shade (e.map B) (e.map R) (e.map A) (e.map x) (e.map y) (e.map E) (e.map p)]
  exact (shade_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((e.transfer (shade_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) ρ).trans
      (shade_sat_l N.ext _ _ _ _ _ _ _ _))

end Embedding
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
