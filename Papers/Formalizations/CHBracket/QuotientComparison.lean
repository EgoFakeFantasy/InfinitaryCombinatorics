import Formalizations.CHBracket.CutCones
import Formalizations.CHBracket.QuotientDense

/-!
# Comparison of Boolean values before and after taking the quotient

The quotient test is density among surviving extensions. For an
internal lower set of tests, this holds exactly when a single
condition in the root generic enforces the ground comparison on
the entire family. This works even for the empty family.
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
variable {J i j p q a b c x y : S.Domain}

namespace System
variable (P : System S J)
variable {B R F X U V W g r : S.Domain} {G : S.Domain → Prop}
    (ρ : Root (S := S) B R P.B P.R F) (u : Generic_d S B R B G)

def InQuotient (F : S.Domain) (G : S.Domain → Prop) (X U : S.Domain) :=
  ∀ p, S.mem p X → Live F G p → ∃ q, Live F G q ∧ P.Le q p ∧ S.mem q U

include ρ u

theorem restrict_root (h : G g)
    (a : ∀ p, S.mem p X → BelowRoot_d (S := S) R F p g → S.mem p U)
    (l : P.Lower X) : P.InQuotient F G X U := by
  intro p k m
  obtain ⟨q,j,e,t⟩ := ρ.strengthen u m h
  exact ⟨q,j,e,a q (l.2 _ k _ (ρ.has j) e) t⟩

theorem lift_root (l : P.Lower X) (o : P.Open U) (t : P.InQuotient F G X U) :
    ∃ g, G g ∧ ∀ p, S.mem p X → BelowRoot_d (S := S) R F p g → S.mem p U := by
  obtain ⟨V,n⟩ := P.complement U
  have Z := P.zf
  obtainₛ A, h := ⟪p ∈ X | p ∈ V⟫
  obtain ⟨g,k,a⟩ := ρ.uniform P.z u (X := A) (by
    intro p m b
    obtain ⟨x,v⟩ := (h _).mp m
    obtain ⟨q,j,e,r⟩ := t _ x b
    exact ((n _).mp v).2 _ (ρ.has j) e r)
  refine ⟨g,k,fun p m e => (P.neg_neg o n p).mpr ⟨l.1 _ m,?_⟩⟩
  intro q j b v
  exact a _ ((h q).mpr ⟨l.2 _ m _ j b,v⟩) (ρ.lower j b e (u.proper g k).1)

theorem quotient_iff (l : P.Lower X) (o : P.Open U) :
    P.InQuotient F G X U ↔
      ∃ g, G g ∧ ∀ p, S.mem p X → BelowRoot_d (S := S) R F p g → S.mem p U :=
  ⟨P.lift_root ρ u l o,fun ⟨_,g,t⟩ => P.restrict_root ρ u g t l⟩

theorem quotient_dense (l : P.Lower X)
    (d : ∀ p, S.mem p X → ∃ q, P.Has q ∧ P.Le q p ∧ S.mem q U) :
    P.InQuotient F G X U :=
  fun p h b => ρ.survives P.z u b (fun q k e => d q (l.2 p h q k e))

end System
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
