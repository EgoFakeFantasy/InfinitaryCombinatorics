import Formalizations.CHBracket.LiftedFiltration
import Formalizations.CHBracket.ColorReading

/-!
# Images of ordinal enumerations under a cut embedding

For a set enumerated in the source by a fixed ordinal, moving
the enumeration identifies every member of the image.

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

set_predicate Lists_d / lists_m (A B F) in S :=
  ⟪fn0_sat_l(A,B,F) ∧ ∀ x ∈ B, ∃ i ∈ A, rd_entry0_sat_l(i,x,F)⟫

theorem lists_delta {n} (A B F : Term n) : (lists_m A B F).IsDelta0 :=
  .conj (fn0_delta_l ..) <| .forallMem _ <| .existsMem _ (rd_entry0_delta_l ..)

theorem TransitiveModel.lists (M : TransitiveModel S) (A B F : M.X.Domain) :
    Lists_d (S := M.X) A B F ↔ Lists_d (S := S) A.val B.val F.val := by
  let ρ : Env M.X 3 := ⟨![A,B,F],fun _ => A⟩
  exact (lists_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((M.delta (lists_delta ..) ρ).trans (lists_sat_l M.z.1 _ _ _ _))

theorem Embedding.lists {M N : TransitiveModel S} (e : Embedding M N)
    (A B F : M.X.Domain) :
    Lists_d A.val B.val F.val ↔ Lists_d (e.map A).val (e.map B).val (e.map F).val := by
  let ρ : Env M.X 3 := ⟨![A,B,F],fun _ => A⟩
  rw [← M.lists A B F, ← N.lists (e.map A) (e.map B) (e.map F)]
  exact (lists_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((e.transfer (lists_m_freeClosed _ _ _ rfl rfl rfl) ρ).trans
      (lists_sat_l N.ext _ _ _ _))

namespace Lifted
variable (T : Lifted S κ w) {x d F : S.Domain}

theorem limited (m : S.mem x T.W.U) (a : S.mem d κ) (u : S.mem F T.W.U)
    (f : Lists_d (S := S) d x F) (y) (v : S.mem y (T.A.j ⟨x,m⟩).val) :
    ∃ z, ∃ l : S.mem z x, (T.A.j ⟨_,T.W.down m l⟩).val = y := by
  have h := (T.j₁.lists ⟨d,T.W.small a⟩ ⟨x,m⟩ ⟨F,u⟩).mp f
  obtain ⟨i,b,e⟩ := h.2 y v
  rw [show (T.j₁.map ⟨d,T.W.small a⟩).val = d from T.A.fixes a] at b
  have k := T.W.ord.transitive _ a _ b
  obtain ⟨z,l,r⟩ := f.1.2.1 i b
  have q := (T.j₁.entry ⟨_,T.W.small k⟩ ⟨_,T.W.down m l⟩ ⟨_,u⟩).mp r
  rw [show (T.j₁.map ⟨i,T.W.small k⟩).val = i from T.A.fixes k] at q
  exact ⟨_,l,(fn0_function_l T.W.kp h.1).1.2 _ _ _ q e⟩

end Lifted

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
