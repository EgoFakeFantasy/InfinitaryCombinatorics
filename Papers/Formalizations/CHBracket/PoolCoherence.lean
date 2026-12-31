import Formalizations.CHBracket.OpenSeparation
import Formalizations.CHBracket.LastCofinal
import Formalizations.CHBracket.PoolSmall
import Formalizations.CHBracket.PoolSchedule

/-!
# Making all marks coherent at a new vertex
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
open Object Last
variable {M γ₀ δ₀ ν₀ ν₁ x₀ x₁ B₀ B₁ : S.Domain}
open Cuts Cuts.Reading Cuts.Reflection Palette
variable {Z₀ Z₁ C₀ C₁ F₀ F₁ G₀ G₁ Y₀ Y₁ U₀ U₁ e α₀ ξ₀ x' y' : S.Domain}

set_predicate Coherent_d / coherent_m (X B V Z₀ J i) in S :=
  ⟪∀ r ∈ X, ∀ s ∈ X, rd_entry0_sat_l(i,r,J) → rd_entry0_sat_l(i,s,J) →
    Together_d(B,V,Z₀,r,s)⟫

set_predicate Restrict_d / poolRestrict_m (B V Z₀ J x W) in S :=
  ⟪∃ r s, kpair0_sat_l(x,r,s) ∧ ∀ i ∈ W, rd_entry0_sat_l(i,r,J) →
    rd_entry0_sat_l(i,s,J) → Together_d(B,V,Z₀,r,s)⟫

include Z

theoremₛ insert_small (hw : S.IsOmega w) (inf : Inf) (a : card A X) (x : S.Domain) :
    ∃ B, card B X ∧ ∀ y, S.mem y B ↔ S.mem y A ∨ y = x := by
  obtain ⟨T,h⟩ := KP.exists_pair kp x x
  obtain ⟨o,_,m⟩ := hw.1.1
  obtainₛ F, f, e := ⟪y ∈ T ↦ z ∈ w | z = o⟫ using pairs
  have eq y : S.mem y T ↔ y = x := (h _).trans (Iff.of_eq (or_self _))
  have small : card T w := by
    refine ⟨F,f,fun y z _ i j => ?_⟩
    exact ((eq _).mp (f.input_mem_of_pairMember i)).trans
      ((eq _).mp (f.input_mem_of_pairMember j)).symm
  obtain ⟨B,d⟩ := KP.exists_unionOfTwo kp A T
  exact ⟨B,ZF.infinite_union_two_l pairs zf hw inf a (le_comp zf small inf.2) d,
    fun _ => (d _).trans (or_congr Iff.rfl (eq _))⟩

theoremₛ coherent (hw : S.IsOmega w) (hx : S.IsHartogsNumber pairs X w)
    (reg : S.IsRegularCardinal pairs κ) (xk : S.mem X κ)
    (large : LargeSets_d pairs κ X D)
    (sep : Separates_d (S := S) κ D B V Z₀ J) (m : S.mem W D) :
    ∃ Y, S.mem Y D ∧ S.MemberSubset Y W ∧
      ∀ j, S.mem j Y → S.mem X j ∧ Coherent_d (S := S) X B V Z₀ J j := by
  have inf := (first Z hw hx).1
  have xx : card X X := ZF.exists_inclusionInjection zf pairs (fun _ i => i)
  obtain ⟨P,p⟩ := KP.kprod_exists_l kp X X
  have sz := ZF.infinite_product_l pairs zf hw inf xx xx p
  let ρ := ((((Definable.nilEnv B).push B).push V).push Z₀).push J
  let φ : BinarySchema 4 := {
    code := closedₛ poolRestrict_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x W : φ.denote ρ x W ↔ Restrict_d (S := S) B V Z₀ J x W :=
    readₛ poolRestrict_sat_l Z.1 ((ρ.push x).push W) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨T,t,s,_,l⟩ := choose_small Z inf.1.1 sz φ ρ _ read (B := D) (by
    intro x v
    obtain ⟨r,h,u,j,k⟩ := (p _).mp v
    by_cases a : Together_d (S := S) B V Z₀ r u
    · exact ⟨W,m,r,u,k,fun _ _ _ _ => a⟩
    obtain ⟨W',n,g⟩ := sep r (reg.1.1.transitive _ xk _ h) u (reg.1.1.transitive _ xk _ j) a
    exact ⟨W',n,r,u,k,fun _ y i j' => (g _ y i j').elim⟩)
  obtain ⟨U,c,u⟩ := insert_small Z hw inf s W
  obtain ⟨A,v,a⟩ := insert_small Z hw inf xx X
  have sub : S.MemberSubset U D := fun _ y => ((u _).mp y).elim (t _) (fun e => e.symm ▸ m)
  have sub' : S.MemberSubset A κ := fun _ y => ((a _).mp y).elim
    (reg.1.1.transitive _ xk _) (fun e => e.symm ▸ xk)
  obtain ⟨Y,n,q,b'⟩ := large.2 _ _ sub sub' c v
  refine ⟨Y,n,q _ ((u _).mpr (.inr rfl)),fun j y => ⟨b' _ ((a _).mpr (.inr rfl)) _ y,?_⟩⟩
  intro r h z g f d
  obtain ⟨x,k⟩ := (kp_pair_l kp).total r z
  obtain ⟨W',w',r',z',k',e⟩ := l x ((p x).mpr ⟨r,h,z,g,k⟩)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ k k'
  exact e _ (q _ ((u _).mpr (.inl w')) _ y) f d

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
