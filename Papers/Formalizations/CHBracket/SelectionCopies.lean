import Formalizations.CHBracket.SelectionSpecifications
import Formalizations.CHBracket.SelectionConfigurations

/-!
# Duplication of a synchronized configuration

Keep all prescribed first bits of each representative while choosing a
second common value at one tail coordinate. Both realizations live in
the same class of the countable cover.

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

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

set_predicate Near_d / selectionNear_m (l x y) in S :=
  ⟪∀ r ∈ l, r ∈ x ↔ r ∈ y⟫

structure Rich (w k α D K B H : S.Domain) : Prop where
  inhabited : ∃ x, S.mem x H
  tails : ∀ x, S.mem x H → S.MemberSubset x B
  copy : ∀ {n l i r X G y}, S.mem n w → S.mem l w → S.mem α i → Rd_entry_d r i K →
    (∃ x, S.mem x X) → (∀ x, S.mem x X → S.MemberSubset x n) →
    Fn0_d X H G → Aligned_d (S := S) k D K G → S.MemberSubset y B →
    (∀ x u, Rd_entry_d x u G → Through_d (S := S) K i y u) →
    ∃ v F, Agree_d (S := S) K i y v ∧ Differ_d (S := S) K i y v ∧
      Fn0_d X H F ∧ Aligned_d (S := S) k D K F ∧
      (∀ x u, Rd_entry_d x u F → Through_d (S := S) K i v u) ∧
      ∀ x u u', Rd_entry_d x u G → Rd_entry_d x u' F → Near_d (S := S) l u u'

theorem Specifications.encode (Z : S.Models ZFC) (hw : S.IsOmega w)
    (v : Specifications (S := S) k w D K B W P₀)
    (hn : S.mem n w) (hl : S.mem l w) (b : ∀ x, S.mem x X → S.MemberSubset x n)
    (f : Fn0_d X H G) :
    ∃ s F, S.mem s W ∧ Code_d (S := S) s l X F ∧
      (∀ x, S.mem x X → ∃ a, Rd_entry_d x a F) ∧
      ∀ x a y, Rd_entry_d x a F → Rd_entry_d x y G → Trunc_d (S := S) l y a := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtainₛ V,pow := ⟪𝒫(l)⟫
  obtain ⟨U,t⟩ := KP.kprod_exists_l kp' X V
  obtainₛ F,c := ⟪p ∈ U | ∃ x a, kpair0_sat_l(p,x,a) ∧
    ∃ y, rd_entry0_sat_l(x,y,G) ∧ historyTrunc_sat_l(l,y,a)⟫
  have q : Table X V F (fun x a => ∃ y, Rd_entry_d x y G ∧ Trunc_d (S := S) l y a) :=
    cut_table kp' t c
  obtain ⟨s,cd⟩ := code Z l X F
  refine ⟨s,F,(v.codes _).mpr ?_,cd,?_,?_⟩
  · obtain ⟨m,hm,nm,lm,_⟩ := later_three Z hw hn hl hl
    have o := (hw.isOrdinal kp').mem hm
    have sub : ∀ x, S.mem x X → S.MemberSubset x m := fun _ hx _ e =>
      o.transitive _ nm _ (b _ hx _ e)
    refine ⟨m,hm,l,lm,X,F,cd,sub,?_⟩
    intro p hp
    obtain ⟨x,hx,y,hy,e⟩ := q.1 _ hp
    exact ⟨x,y,e,sub _ hx,fun _ h => o.transitive _ lm _ ((pow _).mp hy _ h)⟩
  · intro x hx
    obtain ⟨y,_,g⟩ := f.2.1 _ hx
    obtain ⟨a,u⟩ := truncate Z l y
    exact ⟨a,(q.2 _ _).mpr ⟨hx,(pow _).mpr (trunc_sub u),y,g,u⟩⟩
  intro x a y e g
  obtain ⟨_,_,u,m,t'⟩ := (q.2 _ _).mp e
  obtain rfl := fixed Z f g m
  exact t'

theorem Specifications.rich (Z : S.Models ZFC) (hw : S.IsOmega w)
    (v : Specifications (S := S) k w D K B W P₀)
    (u : Configurations (S := S) B K α W P₀ H) : Rich (S := S) w k α D K B H := by
  have zf' := ZFC.models_zf_l Z
  refine ⟨u.inhabited,u.tails,?_⟩
  intro n l i r X G y hn hl ai h ne b f a sy hG
  obtain ⟨s,F,hs,cd,allF,agree⟩ := v.encode Z hw hn hl b f
  obtainₛ L,t := ⟪x ∈ H | selectionThrough_sat_l(K,i,y,x)⟫
  have f' := retarget (H := L) Z f fun _ _ e =>
    (t _).mpr ⟨(coords Z f e).2,hG _ _ e⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z,hz,_⟩ := f'.2.1 _ hx
  have m : Matches_d (S := S) K P₀ H i s y :=
    ⟨L,(v.realize _ _).mpr ⟨hs,fun _ e => u.tails _ ((t _).mp e).1,
      l,X,F,G,cd,f',a,agree⟩,⟨z,hz⟩,fun _ e => (t _).mp e⟩
  obtain ⟨y',g,d,L',e,_,c⟩ := u.duplicate hs ai h sy m
  obtain ⟨_,_,l',X',F',G',cd',fg,ag,k'⟩ := (v.realize _ _).mp e
  obtain ⟨rfl,rfl,rfl⟩ := code_unique cd cd'
  refine ⟨y',G',g,d,retarget Z fg (fun _ _ j => (c _ (coords Z fg j).2).1),ag,
    fun _ _ j => (c _ (coords Z fg j).2).2,?_⟩
  intro x u u' j j' r rl
  obtain ⟨t,ht⟩ := allF _ (coords Z f j).1
  exact (trunc_on (agree _ _ _ ht j) rl).symm.trans (trunc_on (k' _ _ _ ht j') rl)


structure RichSplits (Z : S.Models ZFC) (w k α D K A B C H n s a b : S.Domain) : Prop where
  co : Coordinates (S := S) w k α K A B
  rich : Rich (S := S) w k α D K B H
  depth : S.mem n w
  word : S.MemberSubset s n
  first : S.MemberSubset s A
  split : ∀ {m t}, S.mem m w → S.MemberSubset t m → S.MemberSubset t A →
    S.MemberSubset n m → Trunc_d (S := S) n t s →
    ∀ {Y}, Finite_d (pairing Z) w Y → S.MemberSubset Y H →
      ∃ u v, S.MemberSubset u A ∧ S.MemberSubset v A ∧ Before_d (S := S) K α u v ∧
        Trunc_d (S := S) m u t ∧ Trunc_d (S := S) m v t ∧
        ∀ y, S.mem y Y → Both_d (S := S) C u v y a b

theorem Coordinates.rich_splits (h : Coordinates (S := S) w k α K A B)
    (v : UniformTails h.z w A B K α d C J G) (D : S.Domain) :
    ∃ H n s a b, S.mem a d ∧ S.mem b d ∧ RichSplits h.z w k α D K A B C H n s a b := by
  obtain ⟨W,P,e,sz⟩ := patterns h.z h.hw k D K B
  obtain ⟨z,H,n,s,a,b,_,c,r,u,i,j,l,t,q⟩ := h.uniform_configurations v sz P
  exact ⟨H,n,s,a,b,l,t,h,e.rich h.z h.hw r,u,i,j,
    fun m x y nm p _ fin sub => q _ _ m x y nm p _ fin fun _ f => c _ (sub _ f)⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
