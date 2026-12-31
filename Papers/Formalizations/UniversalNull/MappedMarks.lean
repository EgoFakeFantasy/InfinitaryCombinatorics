import Formalizations.UniversalNull.PayoffTable
import Formalizations.UniversalNull.SlicePartition
import Formalizations.UniversalNull.CutProfile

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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Samples.Average Birth BooleanZF
variable (tab : Pricing.Table_d M w A B T) (ff : fn h B C)
    (mark : ∀ x, M.mem x A → ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Y,
      Mark_d M U x n k Y ↔ ∃ X, Mark_d M T x n k X ∧ ent X Y h)
    (pan : Panel_d pairs B S z J F) (big : Panel_d pairs C V o J G)
    (lift : ∀ j, M.mem j J → ∀ X Y, ent X Y h →
      (Samples.Vote_d M F X j ↔ Samples.Vote_d M G Y j))

include tab ff in
theoremₛ mapped_marks : ∃ U, Pricing.Table_d M w A C U ∧
    ∀ x, M.mem x A → ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Y,
      Mark_d M U x n k Y ↔ ∃ X, Mark_d M T x n k X ∧ ent X Y h := by
  obtainₛ D,dd := ⟪w × w⟫ using pairs
  obtainₛ E,ee := ⟪A × D⟫ using pairs
  obtainₛ L,un := ⟪E ∪ C⟫
  obtainₛ U,_gr,rule := ⟪a,Y ∈ L | ∃ X, entry_sat_l(a,X,T) ∧ entry_sat_l(X,Y,h)⟫ using pairs
  have spec x (hx : M.mem x A) n (hn : M.mem n w) k (hk : M.mem k w) Y :
      Mark_d M U x n k Y ↔ ∃ X, Mark_d M T x n k X ∧ ent X Y h := by
    constructor
    · rintro ⟨a,lab,ay⟩
      obtain ⟨_,_,X,ax,xy⟩ := (rule _ _).mp ay
      exact ⟨X,⟨a,lab,ax⟩,xy⟩
    rintro ⟨X,⟨a,⟨d,nd,ad⟩,ax⟩,xy⟩
    exact ⟨a,⟨d,nd,ad⟩,(rule _ _).mpr ⟨(un _).mpr (.inl ((ee a).mpr ⟨x,hx,d,(dd d).mpr ⟨n,hn,k,hk,nd⟩,ad⟩)),
      (un _).mpr (.inr (ff.output_mem_of_pairMember xy)),X,ax,xy⟩⟩
  refine ⟨U,?_,spec⟩
  intro x hx n hn k hk
  obtain_dep ⟨X,hX,m,one⟩ := tab _ hx _ hn _ hk
  obtain_dep ⟨Y,hY,xy⟩ := ff.2.2 _ hX
  refine ⟨Y,hY,(spec _ hx _ hn _ hk _).mpr ⟨X,m,xy⟩,?_⟩
  intro W mw
  obtain ⟨V,mv,vw⟩ := (spec _ hx _ hn _ hk _).mp mw
  exact ff.1.2 _ _ _ xy (one _ mv ▸ vw)

include tab ff mark pan big lift in
theoremₛ mapped_column (hx : M.mem x A) (col : Column_d pairs w J F T x f) :
    Column_d pairs w J G U x f := by
  refine ⟨col.1,?_⟩
  intro j hj W r jw jr
  obtain_dep ⟨L,_,jl⟩ := pan.choose_spec.2.1.2.2 _ hj
  have read := col.2 _ hj _ _ jl jr
  refine ⟨read.1,?_⟩
  intro n hn k hk
  rw [read.2 _ hn _ hk]
  have eq X Y (xy : ent X Y h) : M.mem X L ↔ M.mem Y W :=
    (vote_at Z pan jl X).symm.trans ((lift _ hj _ _ xy).trans (vote_at Z big jw Y))
  constructor
  · rintro ⟨X,xl,m⟩
    obtain_dep ⟨Y,_,xy⟩ := ff.2.2 _ (mark_mem tab hx hn hk m)
    exact ⟨Y,(eq _ _ xy).mp xl,(mark _ hx _ hn _ hk _).mpr ⟨X,m,xy⟩⟩
  rintro ⟨Y,yw,my⟩
  obtain ⟨X,m,xy⟩ := (mark _ hx _ hn _ hk _).mp my
  exact ⟨X,(eq _ _ xy).mpr yw,m⟩

theoremₛ map_cut_mean (cut : CutMean_d pairs r X f H F J w)
    (pass : ∀ j, M.mem j J → (Samples.Vote_d M F X j ↔ Samples.Vote_d M G Y j)) :
    CutMean_d pairs r Y f H G J w := by
  obtain_dep ⟨g,pr,m⟩ := cut
  refine ⟨g,⟨pr.1,?_⟩,m⟩
  intro j hj s js
  rw [← pass _ hj]
  exact pr.2 _ hj _ js

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
