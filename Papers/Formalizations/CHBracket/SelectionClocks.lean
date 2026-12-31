import Formalizations.CHBracket.SelectionDepth
import Formalizations.CHBracket.SelectionAlignment

/-!
# Finite witnesses for ordered comparisons and colors

Record a time bound on the first differing bit and read both
directed colors at that bound. Every larger level retains the
same information.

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

set_predicate Timed_d / selectionTimed_m (K i l x y) in S :=
  ⟪∃ r ∈ l, rd_entry0_sat_l(r,i,K) ∧ ¬ r ∈ x ∧ r ∈ y ∧
    ∀ s ∈ r, rd_entry0_sat_l(s,i,K) → (s ∈ x ↔ s ∈ y)⟫

set_predicate Visible_d / selectionVisible_m (α H K T C i a b x y l) in S :=
  ⟪(arrayBefore_sat_l(K,i,x,y) → Timed_d(K,i,l,x,y)) ∧
    (Pool.triple_sat_l(C,x,y,a) → selectionAtColor_sat_l(α,H,K,T,l,x,y,a)) ∧
    (Pool.triple_sat_l(C,y,x,b) → selectionAtColor_sat_l(α,H,K,T,l,y,x,b))⟫

theorem timed_cut (o : S.IsOrdinal l) (h : Timed_d (S := S) K i l x y)
    (u' : Trunc_d (S := S) l x u) (v' : Trunc_d (S := S) l y v) :
    Before_d (S := S) K i u v := by
  obtain ⟨r,m,e,a,b,c⟩ := h
  refine ⟨r,e,mt (trunc_on u' m).mp a,(trunc_on v' m).mpr b,?_⟩
  intro s sr d
  have sl := o.transitive _ m _ sr
  exact (trunc_on u' sl).trans ((c _ sr d).trans (trunc_on v' sl).symm)

theorem timed_up (o : S.IsOrdinal l) (s : S.MemberSubset l m)
    (h : Timed_d (S := S) K i l x y) (g : Near_d (S := S) l x u) (q : Near_d (S := S) l y v) :
    Timed_d (S := S) K i m u v := by
  obtain ⟨r,t,e,a,b,c⟩ := h
  refine ⟨r,s _ t,e,mt (g _ t).mpr a,(q _ t).mp b,?_⟩
  intro j jr d
  have jl := o.transitive _ t _ jr
  exact (g _ jl).symm.trans ((c _ jr d).trans (q _ jl))

theorem color_near (h : AtColor_d (S := S) α H K T l x y a)
    (g : Near_d (S := S) l x u) (q : Near_d (S := S) l y v) :
    AtColor_d (S := S) α H K T l u v a := by
  obtain ⟨x',y',p,r,d⟩ := h
  exact ⟨x',y',near_trunc g p,near_trunc q r,d⟩

theorem visible_up (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H)
    (hm : S.mem m w) (lm : S.mem l m)
    (h : Visible_d (S := S) τ.α H K T C i a b x y l) :
    Visible_d (S := S) τ.α H K T C i a b x y m := by
  refine ⟨?_,fun g => extend_decision t sq part hm lm (h.2.1 g),
    fun g => extend_decision t sq part hm lm (h.2.2 g)⟩
  intro e
  obtain ⟨r,u,g⟩ := h.1 e
  exact ⟨r,(t.ordinal.mem hm).transitive _ lm _ u,g⟩

theorem color_time (t : ReadingTree τ g₀ H p K T) (c : Arrays.Represents (S := S) w τ.α H K T C)
    (hl : S.mem l w) (x y a : S.Domain) :
    ∃ m, S.mem m w ∧ (Pool.Triple_d (S := S) C x y a → AtColor_d (S := S) τ.α H K T m x y a) := by
  by_cases h : Pool.Triple_d (S := S) C x y a
  · obtain ⟨_,_,m,u,v,r,s,d⟩ := (c _ _ _).mp h
    exact ⟨m,t.decision_depth d,fun _ => ⟨u,v,r,s,d⟩⟩
  exact ⟨l,hl,fun p => (h p).elim⟩

theorem visible (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H) (c : Arrays.Represents (S := S) w τ.α H K T C)
    (hl : S.mem l w) (i a b x y : S.Domain) :
    ∃ m, S.mem m w ∧ Visible_d (S := S) τ.α H K T C i a b x y m := by
  obtain ⟨j,hj,r⟩ := color_time t c hl x y a
  obtain ⟨k,hk,s⟩ := color_time t c hl y x b
  by_cases e : Before_d (S := S) K i x y
  · obtain ⟨n,h,u⟩ := e
    obtain ⟨m,hm,jm,km,nm⟩ := later_three π.z t.omega hj hk (coords π.z t.schedule.1 h).1
    exact ⟨m,hm,fun _ => ⟨n,nm,h,u⟩,fun g => extend_decision t sq part hm jm (r g),
      fun g => extend_decision t sq part hm km (s g)⟩
  obtain ⟨m,hm,jm,km,_⟩ := later_three π.z t.omega hj hk hl
  exact ⟨m,hm,fun g => (e g).elim,fun g => extend_decision t sq part hm jm (r g),
    fun g => extend_decision t sq part hm km (s g)⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
