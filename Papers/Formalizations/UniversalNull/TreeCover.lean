import Formalizations.UniversalNull.DirectedMajority
import Formalizations.UniversalNull.CompactValue

/-! Finite closed refinements from an arbitrary dense open subset of random forcing cover all but a prescribed open error. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
open RandomInput Prefix
local_alias "nul" => Null_d pairs w P
local_alias "ball" => fun x T => InTree_d M w T x

variable (random : Full_d pairs w P N O)
include hw py random

theoremₛ closed_condition (hs : M.mem s N) :
    ∃ T, Below_d M N O N T s ∧ Closed_d M w P T := by
  obtain ⟨ms,pos⟩ := (random.1 _).mp hs
  apply Classical.byContradiction
  intro none
  refine pos ⟨ms.1,?_⟩
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,C,err,cc,out⟩ := ms.2 _ hj
  obtainₛ T,cut := ⟪x ∈ C | x ∉ U⟫
  have closed : Closed_d M w P T := by
    refine ⟨fun _ h => cc.1 _ ((cut _).mp h).1,?_⟩
    intro x xp xt
    by_cases xu : M.mem x U
    · obtain ⟨k,hk,into⟩ := err.1.2 _ xu
      exact ⟨k,hk,fun y yp xy yt => ((cut _).mp yt).2 (into _ yp xy)⟩
    obtain ⟨n,hn,dec⟩ := cc.2
    exact ⟨n,hn,fun y _ xy yt => xt ((cut _).mpr
      ⟨dec y ((cut _).mp yt).1 x xp (CantorMass.flip xy),xu⟩)⟩
  have small : nul T := by
    apply Classical.byContradiction
    intro nt
    have ht := (random.1 _).mpr ⟨measurable_closed Z hw random closed,nt⟩
    have sub : M.MemberSubset T s :=
      fun x h => (out x ((cut _).mp h).2).mpr ((cut _).mp h).1
    exact none ⟨T,⟨ht,Insertion.proper Z ht,(random.2.1.2.2.2.1 _ ht _ hs).mpr sub⟩,closed⟩
  obtain_dep ⟨V,op,light,hit⟩ := small.2 _ hj
  obtain_dep ⟨W,ew,un⟩ := error_add Z hw py hj sj.predecessor_mem err ⟨op,light⟩
  refine ⟨W,ew.1,ew.2,?_⟩
  intro x hx
  by_cases xu : M.mem x U
  · exact (un _).mpr (.inl xu)
  exact (un _).mpr (.inr (hit _ ((cut _).mpr ⟨(out x xu).mp hx,xu⟩)))

theoremₛ tree_cover (dense : ∀ s, M.mem s N → ∃ t, Below_d M N O N t s ∧ M.mem t I)
    (down : ∀ s, M.mem s I → ∀ t, Below_d M N O N t s → M.mem t I) (hi : M.mem i w) :
    ∃ U L, Error_d pairs w P i U ∧ fin L ∧ M.MemberSubset L I ∧
      (∀ T, M.mem T L → Closed_d M w P T) ∧
      ∀ x, M.mem x P → ¬ M.mem x U → ∃ T, M.mem T L ∧ M.mem x T := by
  obtainₛ J,cut := ⟪T ∈ N | T ∈ I ∧ CantorMass.closed_sat_l(w,P,T)⟫
  have sub : M.MemberSubset J N := fun _ h => ((cut _).mp h).1
  have pred s (hs : M.mem s N) : ∃ t, M.mem t J ∧ Cmp_d M N O N s t := by
    obtain_dep ⟨q,qs,qi⟩ := dense s hs
    obtain_dep ⟨t,tq,ct⟩ := closed_condition Z hw py random qs.1
    exact ⟨t,(cut _).mpr ⟨tq.1,down _ qi _ tq,ct⟩,t,
      below_trans_l random.2.2.1 hs tq qs,random.2.2.1.refl _ tq.1⟩
  have meas t h := ((random.1 _).mp (sub t h)).1
  obtain_dep ⟨X,sup⟩ := supremum Z hw py meas
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨V,ev,cov⟩ := predense_full Z hw random sub pred sup j hj
  obtain_dep ⟨F,count,fj,un⟩ := sup.2.2
  obtain_dep ⟨W,_,L,ew,_,_,fl,lf,hit⟩ := finite_approx Z hw py count
    (fun t h => meas t (fj _ h)) un hj
  obtain_dep ⟨U,err,both⟩ := error_add Z hw py hj sj.predecessor_mem ev ew
  have lt t h := ((cut _).mp (fj t (lf t h))).2
  refine ⟨U,L,err,fl,fun t h => (lt t h).1,fun t h => (lt t h).2,?_⟩
  intro x xp no
  exact hit x (Classical.byContradiction fun h => no ((both x).mpr (.inl (cov x xp h))))
    (fun h => no ((both x).mpr (.inr h)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
