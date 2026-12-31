import Formalizations.CHBracket.PoolSigns
import Formalizations.CHBracket.GroundTestReduction
import Formalizations.CHBracket.PoolConstruction

/-!
# From graded fusion, the one-vertex lemma and reflection to the signed sequence

Haoxuan Ye

These are internal arguments over each model of ZFC, including
nonstandard models. The construction keeps small pools and only uses
fusion along the model's own natural numbers.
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

include Z

theoremₛ signed (hw : S.IsOmega w) (hx : S.IsHartogsNumber pairs X w)
    (base : Base pairs w X K L) (large : LargeSets_d pairs κ X D)
    (paint : Paint_d pairs d κ c) (ma : S.mem a d) (mb : S.mem b d)
    (u : Inputs pairs w X κ D K L c a b Q R J A H f g) :
    ∃ y F G, S.IsSetInjectionFromTo pairs y X κ ∧
      Repeats_d (S := S) X K L F G ∧ Consistent_d (S := S) X K F G ∧
      ∀ ν ξ, S.mem ν X → S.mem ξ X → ν ≠ ξ →
        Opposite_d (S := S) K F G ν ξ ∨ Allowed pairs y c a b ν ξ := by
  obtain ⟨T,plan,hits⟩ := schedule Z hw hx base.size base.witness
  obtain ⟨M,r⟩ := construct Z hw hx large u plan
  obtain ⟨y,inj,fit,ok⟩ := read_vertices Z hx.1 r
  obtain ⟨F,fr⟩ := pull Z inj.1 K f
  obtain ⟨G,gr⟩ := pull Z inj.1 K g
  refine ⟨y,F,G,inj,?_,?_,?_⟩
  · intro V m ν v
    obtain ⟨ξ,s,t,e⟩ := hits _ m _ v
    obtain ⟨i,_,n⟩ := inj.1.2.2 ξ s
    obtain ⟨_,W,p,l⟩ := fit _ _ n
    obtain rfl := plan.1.2 _ _ _ p e
    exact ⟨ξ,s,t,pull_fit fr gr n l⟩
  · intro ν v k t p q
    obtain ⟨i,_,n⟩ := inj.1.2.2 _ v
    exact u.consistent _ (fit _ _ n).1 _ t ((fr _ _ n _ t).mp p) ((gr _ _ n _ t).mp q)
  intro ν ξ v w' n
  obtain ⟨i,i',m⟩ := inj.1.2.2 _ v
  obtain ⟨j,j',l⟩ := inj.1.2.2 _ w'
  have goal : Compatible_d pairs K f g c a b i j := by
    rcases hx.1.compare_eq_l Z.1 v w' with t|t|t
    · exact (n t).elim
    · exact (ok _ _ _ _ t m l).2
    exact reverse_pair Z paint ma mb j' i' (ok _ _ _ _ t l m).2
  exact goal.imp (pull_opp fr gr m l) (fun e => ⟨i,j,m,l,e⟩)

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside

namespace Setup
variable {A : Mixed M} {d K L : M.Domain} {c : A.N.Domain} (t : A.Setup d c)

def HasPools (K L : M.Domain) :=
  ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
    ∃ Q R J B H f g, Pool.Inputs (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X)
      (A.e A.length) (A.e t.T.W.D) (A.e K) (A.e L) c a b Q R J B H f g

theorem signed_of_pools (h : t.Closed)
    (base : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L))
    (p : t.HasPools K L) : A.Signed K L c (A.e d) := by
  obtain ⟨a,b,m,n,Q,R,J,B,H,f,g,u⟩ := p
  exact ⟨a,b,m,n,Pool.signed A.map.zfc A.map.nat A.map.first base (t.large_sets h)
    t.paint m n u⟩

end Setup
end Mixed

def PoolSelection :=
  ∀ {M : Structure.{1}} (A : Mixed M), A.Strong →
    ∀ K L, Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) →
    ∃ X, Light_d (pairing A.P.z) A.length X ∧
      ∀ {d c} (t : A.Setup d c), M.mem X t.T.W.U → t.Closed →
        ∀ (P : t.Product) {H}, P.Readings H → t.HasPools K L

theorem signed_of_pool_selection (u : PoolSelection) : SignedSelection := by
  intro M A s K L b
  obtain ⟨X,l,r⟩ := u A s K L b
  exact ⟨X,l,fun t x h P _ v => t.signed_of_pools h b (r t x h P v)⟩

theorem derive_pools (u : PoolSelection) : Derives strongTheory (forceable noGoal) :=
  derive_signed (signed_of_pool_selection u)

theorem via_pools (u : PoolSelection) (h : Consistent strongTheory) : Separation :=
  via_signed (signed_of_pool_selection u) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
