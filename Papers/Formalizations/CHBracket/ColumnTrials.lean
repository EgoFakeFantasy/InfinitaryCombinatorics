import Formalizations.CHBracket.DiagonalConflicts
import Formalizations.CHBracket.TransferSingle
import Formalizations.CHBracket.ClauseIndex

/-!
# Writing a column trial directly in the first ultrapower

Use elementarity at the fixed ordinals. This avoids having to list
a separate representative for every old column.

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

namespace Transfer
set_predicate ColumnTrial_d / columnTrial_m (B R X g i r u) in S :=
  ⟪u ∈ B ∧ rd_entry0_sat_l(u,g,R) ∧
    ∃ q ∈ B, cell_sat_l(X,i,r,r,q) ∧ rd_entry0_sat_l(u,q,R)⟫

theorem trial_column {U B R X F g i r u : S.Domain}
    (e : Reflection.Column_d (S := S) U B X r F) (a : S.mem i U) :
    ColumnTrial_d (S := S) B R X g i r u ↔ Trial_d (S := S) B R F g i u := by
  exact and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun b => and_congr_left fun _ => (e _ a _ b).symm

end Transfer

open Transfer

theorem Embedding.column_trial {M N : TransitiveModel S} (e : Embedding M N)
    (B R X g i r u : M.X.Domain) :
    ColumnTrial_d (S := M.X) B R X g i r u ↔
    ColumnTrial_d (S := N.X) (e.map B) (e.map R) (e.map X) (e.map g) (e.map i)
      (e.map r) (e.map u) := by
  let ρ : Env M.X 7 := ⟨![B,R,X,g,i,r,u],fun _ => B⟩
  exact (columnTrial_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6)).symm.trans
      ((e.transfer (columnTrial_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) ρ).trans
        (columnTrial_sat_l N.ext _ _ _ _ _ _ _ _))

namespace Lifted
variable (T : Lifted S κ w) {g r i u : S.Domain} {X F : T.M₀.X.Domain}

abbrev atPoint (h : S.mem i κ) : T.M₁.X.Domain := ⟨_,T.M₁.down T.A.contains h⟩

theorem fixed_point (h : S.mem i κ) :
    T.j₁.map ⟨i,T.W.small h⟩ = T.atPoint h := Subtype.ext (T.A.fixes h)

theorem test_column (h : Reflection.Column_d (S := S) κ T.ground.B X.val r F.val)
    (a : S.mem g κ) (b : S.mem i κ) (l : S.mem r κ) (k : S.mem u κ) :
    ColumnTrial_d (S := T.M₁.X) (T.A.j T.B) (T.A.j T.R) (T.A.j X)
      (T.atPoint a) (T.atPoint b) (T.atPoint l) (T.atPoint k) ↔
    Trial_d (S := S) T.ground.B T.ground.R F.val g i u := by
  have e := T.j₁.column_trial T.B T.R X ⟨_,T.W.small a⟩ ⟨_,T.W.small b⟩
    ⟨_,T.W.small l⟩ ⟨_,T.W.small k⟩
  rw [T.fixed_point a,T.fixed_point b,T.fixed_point l,T.fixed_point k] at e
  have v := (T.M₀.column T.W.K T.B X ⟨_,T.W.small l⟩ F).mpr h
  exact e.symm.trans ((trial_column (S := T.M₀.X) (g := ⟨_,T.W.small a⟩)
    (u := ⟨_,T.W.small k⟩) v (i := ⟨_,T.W.small b⟩) b).trans
    (T.M₀.trial T.B T.R F ⟨_,T.W.small a⟩ ⟨_,T.W.small b⟩ ⟨_,T.W.small k⟩))

end Lifted

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
