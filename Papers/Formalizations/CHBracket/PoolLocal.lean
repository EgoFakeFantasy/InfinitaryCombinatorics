import Formalizations.CHBracket.MixedStates

/-!
# Choosing the measure set before the new vertex

A successful local argument at a vertex works at every suitable vertex
carrying one of its marks, on a large set depending on that mark. There
are at most ℵ₁ such marks. Uniformize the large sets for the successful
marks alone. No enumeration of the vertices is needed.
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
variable {H₀ H₁ D₀ D₁ P₀ P₁ R₀ R₁ η₀ : S.Domain}

set_predicate Local_d / local_m (X κ B V Z₀ d C K f g F G a b H Q R h p n J r W) in S :=
  ⟪∀ i ∈ W, i ∈ H → rd_entry0_sat_l(i,r,J) →
    ∃ q ∈ Q, Triple_d(R,n,q,p) ∧ Won_d(X,κ,B,V,Z₀,d,C,K,f,g,F,G,a,b,h,i,q)⟫

include Z

theoremₛ localize (large : LargeSets_d pairs κ X D)
    (Y : S.Domain) (s : S.MemberSubset Y X)
    {l : ℕ} (φ : BinarySchema l) (ρ : Env S l) (rel : S.Domain → S.Domain → Prop)
    (read : ∀ r W, φ.denote ρ r W ↔ rel r W)
    (supply : ∀ r, S.mem r Y → ∃ W, S.mem W D ∧ rel r W) (o : S.IsOrdinal X) :
    ∃ U, S.mem U D ∧ ∀ r, S.mem r Y → ∃ W, S.MemberSubset U W ∧ rel r W := by
  have z := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP z
  obtain ⟨T,t,m,_,u⟩ := choose_small Z o (ZF.exists_inclusionInjection z (pairing Z) s)
    φ ρ rel read supply
  obtain ⟨A,a⟩ := KP.exists_empty kp'
  obtain ⟨U,l,f,_⟩ := large.2 T A t (fun i v => (a i v).elim) m
    (ZF.exists_inclusionInjection z (pairing Z) (fun i v => (a i v).elim))
  refine ⟨U,l,fun r j => ?_⟩
  obtain ⟨W,w,b⟩ := u r j
  exact ⟨W,f W w,b⟩

theoremₛ one_from_local (o : S.IsOrdinal X)
    (large : LargeSets_d pairs κ X D) (J : S.Domain)
    (at_vertex : ∀ p, S.mem p Q → ∀ n, S.mem n w → ∀ i, S.mem i H →
      ∃ r, S.mem r X ∧ Rd_entry_d i r J ∧ ∃ W, S.mem W D ∧
        Local_d (S := S) X κ B V Z₀ d C K f g F G a b H Q R h p n J r W) :
    Step w X κ D B V Z₀ d C K f g F G a b H Q R h := by
  intro p m n k
  obtainₛ Y, y := ⟪r ∈ X | ∃ W ∈ D, local_sat_l(X,κ,B,V,Z₀,d,C,K,f,g,F,G,a,b,H,Q,R,h,p,n,J,r,W)⟫
  let ρ := (((((((((((((((((((((Definable.nilEnv X).push X).push κ).push B).push V).push Z₀).push d).push C).push
    K).push f).push g).push F).push G).push a).push b).push H).push Q).push
    R).push h).push p).push n).push J
  let φ : BinarySchema 21 := {
    code := closedₛ local_m (.bound 22) (.bound 21) (.bound 20) (.bound 19)
      (.bound 18) (.bound 17) (.bound 16) (.bound 15) (.bound 14) (.bound 13)
      (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read r W : φ.denote ρ r W ↔ Local_d (S := S) X κ B V Z₀ d C K f g F G a b H Q R h p n J r W :=
    readₛ local_sat_l Z.1 ((ρ.push r).push W) (.bound 22) (.bound 21) (.bound 20) (.bound 19)
      (.bound 18) (.bound 17) (.bound 16) (.bound 15) (.bound 14) (.bound 13)
      (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨U,u,l⟩ := localize Z large Y (fun _ g' => ((y _).mp g').1)
    φ ρ _ read (fun _ g' => ((y _).mp g').2) o
  refine ⟨U,u,fun i j c => ?_⟩
  obtain ⟨r,z,e,t⟩ := at_vertex _ m _ k _ c
  obtain ⟨W,w,v⟩ := l _ ((y _).mpr ⟨z,t⟩)
  exact v i (w _ j) c e

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
