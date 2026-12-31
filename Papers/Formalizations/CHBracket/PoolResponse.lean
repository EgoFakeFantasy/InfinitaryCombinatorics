import Formalizations.CHBracket.PoolSmall
import Formalizations.CHBracket.MeasureAbove

/-!
# Extending all the current pools at the same new vertex

For each request, first protect its initial grade while meeting the old
vertices by fusion. Intersect the resulting family of ground sets. A
new valid vertex in that intersection works for every request at once.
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

variable {κ X Y A B R C Q : S.Domain}
namespace Pool
open Characteristics.Towers
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o : S.Domain}
local_alias "seq" => fun F i => S.IsSetFunction pairs F ∧ S.IsDomainOf pairs i F
local_alias "func" => S.IsSetFunctionFromTo pairs
local_alias "card" => S.CardinalLessOrEqual pairs
local_alias "Inf" => S.IsInfiniteCardinal pairs w X

def One (w Q R J D H : S.Domain) :=
  ∀ p, S.mem p Q → ∀ k, S.mem k w → ∃ W, S.mem W D ∧
    ∀ j, S.mem j W → S.mem j H → ∃ q, S.mem q Q ∧ Triple_d (S := S) R k q p ∧
      Rd_entry_d j q J

include Z

theoremₛ ready (hw : S.IsOmega w) (g : Graded pairs w Q R) (s : S.MemberSubset A Q)
    (down : Down w Q R J) (d : Dense w A R J E) (c : card E w)
    (one : One w Q R J D H) (prod : S.IsCartesianProduct pairs P A w)
    (b : S.mem x P) : ∃ W, S.mem W D ∧ Admit_d (S := S) Q R J E H x W := by
  obtain ⟨p,a,k,h,v⟩ := (prod _).mp b
  obtain ⟨q,y,m,u⟩ := solve Z hw g s down d c a h
  obtain ⟨W,r,l⟩ := one _ y _ h
  refine ⟨W,r,p,k,v,fun j t n => ?_⟩
  obtain ⟨z,e,f,i⟩ := l _ t n
  exact ⟨z,e,g.trans _ h _ _ _ (s _ a) y e m f,fun _ x =>
    down _ _ _ y e ⟨k,h,f⟩ (u _ x),i⟩

theoremₛ responses (o : S.IsOrdinal X) (prod : S.IsCartesianProduct pairs P A w)
    (sz : card P X) (h : ∀ x, S.mem x P → ∃ q, S.mem q Q ∧ Reply_d (S := S) R J E j x q) :
    ∃ B, S.MemberSubset B Q ∧ card B X ∧ Covers_d (S := S) w R A B ∧
      ∀ q, S.mem q B → All_d (S := S) J E q ∧ Rd_entry_d j q J := by
  let ρ := ((((Definable.nilEnv R).push R).push J).push E).push j
  let φ : BinarySchema 4 := {
    code := closedₛ reply_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x q : φ.denote ρ x q ↔ Reply_d (S := S) R J E j x q :=
    readₛ reply_sat_l Z.1 ((ρ.push x).push q) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨B,b,m,v,u⟩ := choose_small Z o sz φ ρ _ read h
  refine ⟨B,b,m,?_,?_⟩
  · intro p a k c
    obtain ⟨x,t⟩ := (kp_pair_l kp).total p k
    obtain ⟨q,l,p',k',e,r,_⟩ := u _ ((prod x).mpr ⟨p,a,k,c,t⟩)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ t e
    exact ⟨q,l,r⟩
  intro q n
  obtain ⟨_,_,_,_,_,_,a⟩ := v _ n
  exact a

theoremₛ common (hw : S.IsOmega w) (inf : Inf) (large : LargeSets_d pairs κ X D)
    (g : Graded pairs w Q R) (s : S.MemberSubset A Q) (sz : card A X)
    (down : Down w Q R J) (d : Dense w A R J E) (c : card E w)
    (sub : S.MemberSubset E κ) (one : One w Q R J D H) :
    ∃ W, S.mem W D ∧ (∀ i, S.mem i E → ∀ j, S.mem j W → S.mem i j) ∧
      ∀ j, S.mem j W → S.mem j H → ∃ B, S.MemberSubset B Q ∧ card B X ∧
        Covers_d (S := S) w R A B ∧ ∀ q, S.mem q B → All_d (S := S) J E q ∧ Rd_entry_d j q J := by
  obtain ⟨P,prod,size⟩ := questions Z hw inf sz
  let ρ := (((((Definable.nilEnv Q).push Q).push R).push J).push E).push H
  let φ : BinarySchema 5 := {
    code := closedₛ admit_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x W : φ.denote ρ x W ↔ Admit_d (S := S) Q R J E H x W :=
    readₛ admit_sat_l Z.1 ((ρ.push x).push W) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨T,t,m,_,u⟩ := choose_small Z inf.1.1 size φ ρ _ read
    (fun _ b => ready Z hw g s down d c one prod b)
  obtain ⟨W,r,l,e⟩ := large.2 T E t sub m (c.elim fun _ f => inf.2.elim fun _ g' =>
    ZF.exists_compositionInjection zf pairs f g')
  refine ⟨W,r,e,fun j a b => responses Z inf.1.1 prod size ?_⟩
  intro x v
  obtain ⟨Y,y,p,k,f,n⟩ := u x v
  obtain ⟨q,z,z'⟩ := n _ (l _ y _ a) b
  exact ⟨q,z,p,k,f,z'⟩

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
