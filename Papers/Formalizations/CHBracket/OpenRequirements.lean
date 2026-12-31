import Formalizations.CHBracket.SmallOpen
import Formalizations.CHBracket.ClauseSelection

/-!
# Open clauses in terms of a given family of quotient conditions

The test on the left is read directly from a collection of generators.
The actual vertex labels are a set of ordered pairs in the extension.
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
namespace Reading
open Palette
open Cuts.Reflection
variable {Q R N d C X Z' G k H s F U D L A B Y r p : S.Domain}

set_predicate Forces_d / forces_m (Q R Z N d F C j H s) in S :=
  ⟪∀ r ∈ H, ∀ p ∈ Q, rd_entry0_sat_l(p,s,R) →
    ∃ x ∈ Q, rd_entry0_sat_l(x,p,R) ∧
      ∃ k ∈ N, ∃ i ∈ N, ∃ a ∈ d, cell_sat_l(Z,r,k,i,a) ∧
        inOpen_sat_l(Q,R,F,k,x) ∧ colourAt_sat_l(Q,R,C,i,j,a,x)⟫

set_predicate Marked_d / marked_m (U G X L) in S :=
  ⟪∀ i ∈ U, ∀ k ∈ U, rd_entry0_sat_l(i,k,L) ↔ labelAt_sat_l(G,X,i,k)⟫

set_predicate Rectangle_d / rectangle_m (Q R F k s V) in S :=
  ⟪∀ x ∈ Q, inOpen_sat_l(Q,R,F,k,x) → ∀ p, kpair0_sat_l(p,x,s) → p ∈ V⟫

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Meets_d / meets_m (Z N d L c j H) in S using I :=
  ⟪∀ r ∈ H, ∃ k ∈ N, ∃ i ∈ N, ∃ a ∈ d, cell_sat_l(Z,r,k,i,a) ∧
    rd_entry0_sat_l(j,k,L) ∧ Object.edge_sat_l(c,i,j,a)⟫

set_predicate Reflect_d / reflect_m (U d c D Q R L F C) in S using I :=
  ⟪∀ N ∈ U, ∀ H Z, H ⊆ N → ∀ W ∈ D, ∀ s ∈ Q,
    Forces_d(Q,R,Z,N,d,F,C,U,H,s) → ∃ j ∈ W, Meets_d(Z,N,d,L,c,j,H)⟫

end

include Z in
theoremₛ marking (U G X : S.Domain) : ∃ L, Marked_d (S := S) U G X L := by
  obtain ⟨P,g⟩ := KP.kprod_exists_l kp U U
  obtainₛ L, f := ⟪z ∈ P | ∃ i k, kpair0_sat_l(z,i,k) ∧ labelAt_sat_l(G,X,i,k)⟫
  have l := cut_table kp (R := LabelAt_d (S := S) G X) g f
  exact ⟨L,fun i m k n => (l.2 _ _).trans ((and_iff_right m).trans (and_iff_right n))⟩

end Reading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
