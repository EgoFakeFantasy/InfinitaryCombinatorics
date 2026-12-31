import Formalizations.CHBracket.ColorReading
import Formalizations.CHBracket.ColorBoxes

/-!
# A simultaneous failure test for vertex reflection

Rows of a table A are open requirements, indexed by a vertex i and a
test r. A ground table F reads the set of tests requested by the
generic. A refusal chooses one requested test and rules it out below
the current condition. All quantifiers in the failure test are bounded.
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

set_predicate Hit_d / hit_m (B R A i r p) in S :=
  ⟪∃ y ∈ B, rd_entry0_sat_l(p,y,R) ∧ cell_sat_l(A,i,r,r,y)⟫

set_predicate Refusal_d / refusal_m (B R X Y F A i p) in S :=
  ⟪∃ r ∈ X, ∃ q ∈ Y, q ∈ B ∧ rd_entry0_sat_l(r,q,F) ∧ rd_entry0_sat_l(p,q,R) ∧
    ∀ x ∈ B, rd_entry0_sat_l(x,p,R) → ¬ Hit_d(B,R,A,i,r,x)⟫

set_predicate Failure_d / failure_m (B R L X Y F A g) in S :=
  ⟪∀ i ∈ L, ∀ u ∈ B, rd_entry0_sat_l(u,g,R) → ∃ p ∈ B,
    rd_entry0_sat_l(p,u,R) ∧ Refusal_d(B,R,X,Y,F,A,i,p)⟫

variable {n : ℕ}

theorem hit_delta (B R A i r p : Term n) : (hit_m B R A i r p).IsDelta0 :=
  .existsMem _ <| .conj (rd_entry0_delta_l ..) (cell_delta ..)

theorem refusal_delta (B R X Y F A i p : Term n) :
    (refusal_m B R X Y F A i p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (.mem ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (.neg (hit_delta ..))

theorem failure_delta (B R L X Y F A g : Term n) :
    (failure_m B R L X Y F A g).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
    .existsMem _ <| .conj (rd_entry0_delta_l ..) (refusal_delta ..)

end Reflection
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
