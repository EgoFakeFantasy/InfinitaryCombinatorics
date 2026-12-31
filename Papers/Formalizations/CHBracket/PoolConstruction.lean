import Formalizations.CHBracket.PoolDensity
import Formalizations.CHBracket.PoolResponse

/-!
# Building all the vertices and their pools by transfinite dependent choice

The reflection hypothesis concerns a single condition and a countable
set. The set chosen by the one-vertex lemma is fixed before the new
vertex is known. No sequence of length ω₁ is fused.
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

structure Inputs (I : kpair_convention_l.Interpretation S)
    (w X κ D K L c a b Q R J A H f g : S.Domain) : Prop where
  graded : Graded I w Q R
  down : Down w Q R J
  one : One w Q R J D H
  sub : S.MemberSubset A Q
  size : S.CardinalLessOrEqual I A X
  consistent : Consistent_d (S := S) H K f g
  reflect : ∀ V, S.mem V L → ∃ p, S.mem p A ∧ ∀ q, S.mem q Q → Le_d (S := S) w R q p →
    ∀ E, S.MemberSubset E κ → S.MemberSubset E H → S.CardinalLessOrEqual I E w →
      All_d (S := S) J E q → ∀ W, S.mem W D →
        ∃ j, S.mem j W ∧ S.mem j H ∧ Fits_d (S := S) K f g j V ∧
          ∀ i, S.mem i E → Compatible_d I K f g c a b i j

include Z

theoremₛ advance (hw : S.IsOmega w) (hx : S.IsHartogsNumber pairs X w)
    (large : LargeSets_d pairs κ X D)
    (u : Inputs pairs w X κ D K L c a b Q R J A H f g)
    (plan : func T X L) (t : S.mem η X)
    (r : Record pairs w X κ A Q R J H K f g T c a b F η) :
    ∃ y, Row_d pairs w X κ A Q R J H K f g T η y ∧
      ∀ ν z, Rd_entry_d ν z F → Across_d pairs w R J K f g c a b z y := by
  obtain ⟨E,U,e,h,m,s,sz,i,d,l⟩ := collect Z hw hx u.graded u.sub u.size t r
  obtain ⟨W,v,above,reply⟩ := common Z hw (first Z hw hx).1 large u.graded s sz
    u.down d m e u.one
  obtain ⟨V,a',n⟩ := plan.2.2 _ t
  obtain ⟨p,p',y⟩ := u.reflect V a'
  obtain ⟨o,_,o'⟩ := hw.1.1
  obtain ⟨q,q',k,all⟩ := solve Z hw u.graded s u.down d m (i _ p') o'
  obtain ⟨j,j',good,fit,both⟩ := y _ q' ⟨o,o',k⟩ E e h m all _ v
  obtain ⟨B,bs,bc,cov,ok⟩ := reply _ j' good
  obtain ⟨z,pair⟩ := (kp_pair_l kp).total j B
  refine ⟨z,⟨j,B,pair,(large.1 _ v).1 _ j',good,⟨V,n,fit⟩,bs,bc,
    fun _ b' => cov _ (i _ b'),fun _ b' => (ok _ b').2⟩,?_⟩
  intro ν x n'
  obtain ⟨a,C,c',_⟩ := r.parts _ _ n'
  obtain ⟨b',s'⟩ := l ν x a C n' c'
  exact ⟨a,C,j,B,c',pair,above _ b' _ j',both _ b',
    fun _ g' => cov _ (s' _ g'),fun _ g' => (ok _ g').1 _ b'⟩

theoremₛ construct (hw : S.IsOmega w) (hx : S.IsHartogsNumber pairs X w)
    (large : LargeSets_d pairs κ X D)
    (u : Inputs pairs w X κ D K L c a b Q R J A H f g) (plan : func T X L) :
    ∃ F, Record pairs w X κ A Q R J H K f g T c a b F X := by
  let ρ := (((((((((((((((Definable.nilEnv w).push w).push X).push κ).push A).push Q).push R).push J).push H).push
    K).push f).push g).push T).push c).push a).push b
  let φ : BinarySchema 15 := {
    code := closedₛ next_m (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12)
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read F y : φ.denote ρ F y ↔ Next_d pairs w X κ A Q R J H K f g T c a b F y :=
    readₛ next_sat_l pairs Z.1 ((ρ.push F).push y) (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12)
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨F,r,s,l⟩ := Characteristics.Towers.build Z hw hx.1
    (Row_d pairs w X κ A Q R J H K f g T)
    (fun _ _ z y => Across_d pairs w R J K f g c a b z y) φ ρ read
    (fun _ _ h t j k => advance Z hw hx large u plan h ⟨t,j,k⟩)
  exact ⟨F,r,s,l⟩

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
