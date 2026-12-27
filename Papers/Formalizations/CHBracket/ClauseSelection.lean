import Formalizations.CHBracket.ClauseReading

/-!
# Colored alternatives, stated in the generic extension

Each requested clause is an arbitrary disjunction of a basic label
test together with a color on an edge from an earlier vertex.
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

set_predicate LabelAt_d / labelAt_m (G X j k) in S :=
  ⟪∃ p ∈ G, cell_sat_l(X,j,k,k,p)⟫

set_predicate Alternatives_d / alternatives_m (Q R Z N d X C j r x) in S :=
  ⟪∃ k ∈ N, ∃ i ∈ N, ∃ a ∈ d, cell_sat_l(Z,r,k,i,a) ∧
    hit_sat_l(Q,R,X,j,k,x) ∧ colourAt_sat_l(Q,R,C,i,j,a,x)⟫

set_predicate Requires_d / requires_m (Q R Z N d X C j H s) in S :=
  ⟪∀ r ∈ H, ∀ p ∈ Q, rd_entry0_sat_l(p,s,R) →
    ∃ x ∈ Q, rd_entry0_sat_l(x,p,R) ∧ Alternatives_d(Q,R,Z,N,d,X,C,j,r,x)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Succeeds_d / succeeds_m (G Z N d X c j H) in S using I :=
  ⟪∀ r ∈ H, ∃ k ∈ N, ∃ i ∈ N, ∃ a ∈ d, cell_sat_l(Z,r,k,i,a) ∧
    labelAt_sat_l(G,X,j,k) ∧ Object.edge_sat_l(c,i,j,a)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate ClauseReflection_d / clauseReflection_m (U d c L G Q R X Y C) in S using I :=
  ⟪∀ N ∈ U, ∀ H Z, H ⊆ N → ∀ W ∈ L, ∀ s ∈ Q, requires_sat_l(Q,R,Z,N,d,Y,C,U,H,s) →
    ∃ j ∈ W, succeeds_sat_l(G,Z,N,d,X,c,j,H)⟫

end Reflection
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
