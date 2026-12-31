import Formalizations.CHBracket.PoolSchedule
import Formalizations.CHBracket.ArrayHistories

/-!
# Schedules with cofinal repetitions in the internal naturals

An injection of jobs times the naturals suffices. A bounded set
of repetitions would give an injection of omega into a finite ordinal.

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

set_predicate Recurs_d / arrayRecurs_m (w X F) in S :=
  ⟪fn0_sat_l(w,X,F) ∧ ∀ x ∈ X, ∀ n ∈ w, ∃ m ∈ w, n ∈ m ∧ rd_entry0_sat_l(m,x,F)⟫

include Z

theoremₛ nat_slot (hw : S.IsOmega w) (prod : S.IsCartesianProduct pairs T X w)
    (inj : S.IsSetInjectionFromTo pairs F T w) (hx : S.mem x X) (hn : S.mem n w) :
    ∃ m, S.mem m w ∧ S.mem n m ∧ Pool.Slot_d (S := S) F x m := by
  by_contra bad
  obtain ⟨r,sc,hr⟩ := hw.1.2 _ hn
  obtainₛ G,fn,spec := ⟪u ∈ w ↦ j ∈ r | ∃ z, kpair0_sat_l(z,x,u) ∧ rd_entry0_sat_l(z,j,F)⟫
    using pairs
  case total =>
    intro u a
    obtain ⟨z,b⟩ := (pairing Z).total x u
    obtain ⟨j,_,e⟩ := inj.1.2.2 z ((prod _).mpr ⟨x,hx,u,a,b⟩)
    exact ⟨j,z,b,e⟩
  case bound =>
    rintro u j _ ⟨z,b,y⟩
    have c := inj.1.output_mem_of_pairMember y
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 c hn with rfl|g|g
    · exact sc.predecessor_mem
    · exact succ_sub sc _ g
    exact (bad ⟨j,c,g,z,u,b,y⟩).elim
  case unique =>
    rintro u _ j k ⟨x,a,b⟩ ⟨y,c,d⟩
    obtain rfl := (pairing Z).unique a c
    exact inj.1.1.2 _ _ _ b d
  refine ZF.omega_not_le_finite_l pairs zf hw r hr ⟨G,fn,?_⟩
  intro u v j a b
  obtain ⟨_,x,p,e⟩ := (spec _ _).mp a
  obtain ⟨_,y,q,d⟩ := (spec _ _).mp b
  obtain rfl := inj.2 _ _ _ e d
  exact (kpair_injective_l _ p q).2

theoremₛ clock (hw : S.IsOmega w) (sz : S.CardinalLessOrEqual pairs X w)
    (ne : ∃ x, S.mem x X) : ∃ G, Recurs_d (S := S) w X G := by
  obtain ⟨T,prod⟩ := KP.kprod_exists_l kp X w
  obtain ⟨F,inj⟩ := ZF.countable_product_l pairs zf hw sz
    (ZF.exists_inclusionInjection zf pairs (fun _ l => l)) prod
  obtain ⟨x,hx⟩ := ne
  have det {i V U} (a : Pool.Slot_d (S := S) F V i) (b : Pool.Slot_d (S := S) F U i) :=
    Pool.slot_unique Z inj a b
  obtainₛ G,fn,spec := ⟪i ∈ w ↦ V ∈ X |
    Pool.slot_sat_l(F,V,i) ∨ ((¬ ∃ U, Pool.slot_sat_l(F,U,i)) ∧ V = x)⟫ using pairs
  case total =>
    intro i _
    by_cases a : ∃ U, Pool.Slot_d (S := S) F U i
    · exact ⟨_,.inl a.choose_spec⟩
    exact ⟨x,.inr ⟨a,rfl⟩⟩
  case bound =>
    rintro i V _ (⟨z,u,e,y⟩|⟨_,rfl⟩)
    · obtain ⟨U,l,t,_,r⟩ := (prod _).mp (inj.1.input_mem_of_pairMember y)
      exact (kpair_injective_l _ r e).1 ▸ l
    exact hx
  case unique =>
    rintro i _ V U (r|⟨a,rfl⟩) (s|⟨b,rfl⟩)
    · exact det r s
    · exact (b ⟨_,r⟩).elim
    · exact (a ⟨_,s⟩).elim
    rfl
  refine ⟨G,fn0_of_function_l kp fn,?_⟩
  intro V h i m
  obtain ⟨j,t,u,e⟩ := nat_slot Z hw prod inj h m
  exact ⟨j,t,u,(spec _ _).mpr ⟨t,.inl e⟩⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
