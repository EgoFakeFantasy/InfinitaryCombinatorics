import Formalizations.CHBracket.StageStable
import Formalizations.CHBracket.StageFusion

/-!
# A common threshold for an internally finite budget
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
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}

structure Readout (g₀ : Grades π w) (α F d₀ : S.Domain) : Prop where
  hw : S.IsOmega w
  ak : S.mem α π.k
  ld : π.Level α d₀
  choose : ∀ a, Subroot π α d₀ a → ∀ n, S.mem n w →
    ∃ b p, Subroot π α a b ∧ Label π α F n p b
  descend : ∀ a, Subroot π α d₀ a → ∀ n j p q, S.mem n w → S.mem j w → S.mem n j →
    Label π α F n p a → Label π α F j q a → Improves π α a p q
  stable : ∀ a, Subroot π α d₀ a → ∀ i, g₀.Active i → ¬ S.mem i α → ∀ m, S.mem m w →
    ∃ b n, Subroot π α a b ∧ S.mem n w ∧ Settles g₀ α F i m b n

set_predicate Threshold_d / stageThreshold_m (k w B R L E N α F a A) in S :=
  ⟪∃ b ∈ B, stageSubroot_sat_l(k,B,R,L,α,a,b) ∧
    ∃ n ∈ w, stageSteady_sat_l(k,w,B,R,L,E,N,α,F,A,b,n)⟫

namespace Readout
variable (v₀ : Readout g₀ α F d₀)
include v₀

theorem threshold (da : Subroot π α d₀ a) (fin : Finite_d (pairing π.z) w A) :
    ∃ b n, Subroot π α a b ∧ S.mem n w ∧ Steady g₀ α F A b n := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  have ow := v₀.hw.isOrdinal kp'
  let ρ := ((((((((((Definable.nilEnv π.k).push π.k).push w).push π.B).push π.R).push π.L).push g₀.E).push g₀.N).push α).push F).push a
  let φ : UnarySchema 10 := {
    code := closedₛ stageThreshold_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X : φ.denote ρ X ↔ Threshold_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N α F a X :=
    readₛ stageThreshold_sat_l π.z.1 (ρ.push X) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices h : φ.denote ρ A by
    obtain ⟨b,_,l,n,hn,v⟩ := (read A).mp h
    exact ⟨b,n,l,hn,v⟩
  refine ZF.finite_ind_l (pairing π.z) zf' v₀.hw φ ρ ?_ ?_ A fin
  · intro O e
    obtain ⟨n,_,hn⟩ := v₀.hw.1.1
    refine (read _).mpr ⟨a,da.1.1,sub_refl π da.1,n,hn,?_⟩
    rintro _ _ _ _ _ ⟨_,_,l⟩
    exact (e _ l).elim
  intro X x Y _ ih add
  obtain ⟨b,hb,ab,n,hn,u⟩ := (read _).mp ih
  apply (read _).mpr
  by_cases l : ∃ i m, g₀.Active i ∧ ¬ S.mem i α ∧ S.mem m w ∧ KPair_d S x i m
  · obtain ⟨i,m,ei,ia,hm,p⟩ := l
    obtain ⟨c,r,bc,hr,v⟩ := v₀.stable b (sub_trans π v₀.ld da ab) _ ei ia _ hm
    obtain ⟨j,hj,nj,rj,_⟩ := later_three π.z v₀.hw hn hr hr
    have oj := ow.mem hj
    have z := steady_down g₀ ab.1 u bc (oj.transitive.memberSubset nj)
    have k₀ := settles_down g₀ bc.1 v (sub_refl π bc.1) (oj.transitive.memberSubset rj)
    refine ⟨c,bc.1.1,sub_trans π da.1 ab bc,j,hj,?_⟩
    rintro i' e h m' b' ⟨y,t,d⟩
    rcases (add _).mp d with y'|rfl
    · exact z _ e h _ b' ⟨_,t,y'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ p t
    exact k₀
  refine ⟨b,hb,ab,n,hn,?_⟩
  rintro i ei ia m hm ⟨y,t,d⟩
  rcases (add _).mp d with y'|rfl
  · exact u _ ei ia _ hm ⟨_,t,y'⟩
  exact (l ⟨_,_,ei,ia,hm,t⟩).elim

end Readout
end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
