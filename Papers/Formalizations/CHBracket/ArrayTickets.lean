import Formalizations.CHBracket.ArrayWords
import Formalizations.CHBracket.StageFusion
import Formalizations.CHBracket.ArrayLevels

/-!
# Revisiting earlier support enumerations

At a time t the scheduler specifies an earlier level n, a potential
history x and an index k in the support enumeration of its condition.
Every such triple occurs cofinally. Invalid histories will reserve
splits of the first coordinate.

Haoxuan Ye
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
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

set_predicate Ticket_d / arrayTicket_m (D n x k t) in S :=
  ⟪∃ u v, kpair0_sat_l(u,n,x) ∧ kpair0_sat_l(v,u,k) ∧ rd_entry0_sat_l(t,v,D)⟫

structure Fair (w D : S.Domain) : Prop where
  unique : ∀ {t n x k m y l}, Ticket_d (S := S) D n x k t →
    Ticket_d (S := S) D m y l t → n = m ∧ x = y ∧ k = l
  late : ∀ {n x k m}, S.mem n w → Word_d (S := S) w x → S.mem k w → S.mem m w →
    ∃ t, S.mem t w ∧ S.mem n t ∧ S.mem m t ∧ Ticket_d (S := S) D n x k t

include Z in
theoremₛ tickets (hw : S.IsOmega w) : ∃ D, Fair (S := S) w D := by
  obtain ⟨X,a,b⟩ := words Z hw
  obtain ⟨U,u⟩ := KP.kprod_exists_l kp w X
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp U w
  have c : S.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf _ (fun _ m => m)
  have sz := ZF.countable_product_l pairs zf hw (ZF.countable_product_l pairs zf hw c b u) c v
  have total : ∀ n x k, S.mem n w → Word_d (S := S) w x → S.mem k w →
      ∃ p q, KPair_d S p n x ∧ KPair_d S q p k ∧ S.mem q V := by
    intro n x k hn hx hk
    obtain ⟨p,f⟩ := (pairing Z).total n x
    obtain ⟨q,g⟩ := (pairing Z).total p k
    exact ⟨p,q,f,g,(v _).mpr ⟨_,(u _).mpr ⟨_,hn,_,(a _).mpr hx,f⟩,_,hk,g⟩⟩
  obtain ⟨o,_,ho⟩ := hw.1.1
  obtain ⟨_,_,_,_,m⟩ := total o o o ho ⟨_,ho,fun _ l => l⟩ ho
  obtain ⟨D,h,r⟩ := clock Z hw sz ⟨_,m⟩
  refine ⟨D,⟨?_,?_⟩⟩
  · rintro _ _ _ _ _ _ _ ⟨_,_,g,f,l⟩ ⟨_,_,g',f',l'⟩
    obtain rfl := fixed Z h l l'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ f f'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ g g'
    exact ⟨rfl,rfl,rfl⟩
  intro n x k l hn hx hk hl
  obtain ⟨p,q,f,g,j⟩ := total n x k hn hx hk
  obtain ⟨s,hs,ns,ls,_⟩ := later_three Z hw hn hl hl
  obtain ⟨t,ht,st,e⟩ := r _ j _ hs
  have tr := ((hw.isOrdinal kp).mem ht).transitive
  exact ⟨t,ht,tr _ st _ ns,tr _ st _ ls,p,q,f,g,e⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
