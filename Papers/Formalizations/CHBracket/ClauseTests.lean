import Formalizations.CHBracket.ReflectTests

/-!
# Open clauses combining label tests with colors

An option at index r specifies a label test k, an earlier vertex i
and an allowed color a. The relation of options is read using a
bounded root name F. The three witnesses can be different conditions
above a common refinement.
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
namespace Reflection
open Palette
variable {B R L X Y F A i r g p s x q u v : S.Domain} {G : S.Domain → Prop}
variable {D N K H T t d k j a : S.Domain}

set_predicate Option_d / option_m (F r k i a q) in S :=
  ⟪∃ u ∈ F, ∃ s ∈ u, ∃ z ∈ s, kpair0_sat_l(u,z,q) ∧ box_sat_l(z,r,k,i,a)⟫

set_predicate ColourAt_d / colourAt_m (B R C i j a p) in S :=
  ⟪∃ y ∈ B, rd_entry0_sat_l(p,y,R) ∧ cell_sat_l(C,i,j,a,y)⟫

set_predicate Clause_d / clause_m (B R N d Y F X C j r p) in S :=
  ⟪∃ k ∈ N, ∃ i ∈ N, ∃ a ∈ d, ∃ q ∈ Y, q ∈ B ∧ Option_d(F,r,k,i,a,q) ∧
    rd_entry0_sat_l(p,q,R) ∧ hit_sat_l(B,R,X,j,k,p) ∧ ColourAt_d(B,R,C,i,j,a,p)⟫

set_predicate Index_d / index_m (U B R N d Y F X C D) in S :=
  ⟪∀ j ∈ U, ∀ r ∈ N, ∀ p ∈ B,
    cell_sat_l(D,j,r,r,p) ↔ Clause_d(B,R,N,d,Y,F,X,C,j,r,p)⟫

set_predicate Column_d / column_m (U B X k F) in S :=
  ⟪∀ i ∈ U, ∀ p ∈ B, rd_entry0_sat_l(i,p,F) ↔ cell_sat_l(X,i,k,k,p)⟫

variable {n : ℕ}

theorem option_delta (F r k i a q : Term n) : (option_m F r k i a q).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) (box_delta ..)

theorem colourAt_delta (B R C i j a p : Term n) : (colourAt_m B R C i j a p).IsDelta0 :=
  .existsMem _ <| .conj (rd_entry0_delta_l ..) (cell_delta ..)

theorem clause_delta (B R N d Y F X C j r p : Term n) :
    (clause_m B R N d Y F X C j r p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (.mem ..) <|
    .conj (option_delta ..) <| .conj (rd_entry0_delta_l ..) <|
      .conj (hit_delta ..) (colourAt_delta ..)

theorem index_delta (U B R N d Y F X C D : Term n) : (index_m U B R N d Y F X C D).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .forallMem _ <| .iff (cell_delta ..) (clause_delta ..)

theorem column_delta (U B X k F : Term n) : (column_m U B X k F).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .iff (rd_entry0_delta_l ..) (cell_delta ..)

theorem option_iff :
    Option_d (S := S) F r k i a q ↔ ∃ z, Box_d (S := S) z r k i a ∧ Rd_entry_d z q F := by
  constructor
  · rintro ⟨u,m,_,_,z,_,h,b⟩
    exact ⟨z,b,u,h,m⟩
  rintro ⟨z,b,u,h,m⟩
  obtain ⟨s,t,v,w,l⟩ := h
  exact ⟨u,m,s,(l _).mpr (.inl rfl),z,(v _).mpr rfl,⟨s,t,v,w,l⟩,b⟩

end Reflection
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
