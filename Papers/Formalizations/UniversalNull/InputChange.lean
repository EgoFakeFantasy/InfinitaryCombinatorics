import Formalizations.UniversalNull.SpatialPullback
import Formalizations.UniversalNull.TableChart
import Formalizations.UniversalNull.PrefixRestriction

/-! Realize a chart as a complete Boolean substitution on all sections. Columns are fixed and a section dies precisely when it misses the range. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
variable (adm : Admissible_d pairs w P h l)
variable {χ A' : M.Domain} (chart : PrefixChart_d pairs w P n a U h l A' g) (ha : M.mem a P)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate InputChange_d / inputChange_m (P D V z Φ Ψ g s χ) in M using Λ :=
  ⟪BooleanZF.cbh_sat_l(D,V,z,D,V,z,χ) ∧
    (∀ p x, entry_sat_l(p,x,Φ) → entry_sat_l(x,x,χ)) ∧
    (∀ Y X y x, pre_sat_l(P,g,Y,X) → entry_sat_l(Y,y,Ψ) → entry_sat_l(X,x,Ψ) →
      entry_sat_l(y,x,χ)) ∧
    ∀ y ∈ D, entry_sat_l(y,z,χ) ↔ BooleanZF.meet_sat_d(D,V,y,s,z)⟫

include chart in
theoremₛ chart_pre (pre : Pre_d M P g Y X) (via' : Pre_d M P h Y Q) :
    Prefix.Pull_d pairs w P n a Q X := by
  obtain_dep ⟨_,_,_,_,_,_,read⟩ := chart
  intro t
  rw [pre]
  constructor
  · rintro ⟨ht,y,hy,ty⟩
    obtain_dep ⟨_,u,hu,tu,uy⟩ := (read _ _).mp ty
    exact ⟨ht,u,(via' _).mpr ⟨hu,y,hy,uy⟩,tu⟩
  rintro ⟨ht,u,hu,tu⟩
  obtain_dep ⟨hp,y,hy,uy⟩ := (via' _).mp hu
  exact ⟨ht,y,hy,(read _ _).mpr ⟨ht,u,hp,tu,uy⟩⟩

include hw py onto bs stage part chart ha in
theoremₛ input_change :
    ∃ r χ, ent A' r Ψ ∧ InputChange_d pairs P D V z Φ Ψ g r χ := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  have ch := chart
  obtain_dep ⟨hn,cap,adm,range,cl,_,_⟩ := ch
  obtain_dep ⟨s,_,us⟩ := cm.1 _ (clopen_tube hn cap)
  obtain_dep ⟨r,hr,ar⟩ := cm.1 _ cl
  obtain_dep ⟨η,ph,pc,pe,null⟩ := prefix_restriction Z hw py enum onto bs stage part hn ha cap us
  obtain_dep ⟨τ,sh,bj,sc,se⟩ := spatial_pullback Z hw py enum onto stage adm
  have rs := se _ _ _ _ range ar us
  obtain_dep ⟨χ,fc,comp⟩ := compose_graph Z sh ph
  refine ⟨r,χ,ar,compose_complete Z sh ph comp fc,?_,?_,?_⟩
  · exact fun p x px => (comp _ _).mpr ⟨x,sc _ _ px,pc _ _ px⟩
  · intro Y X y x pre yy xx
    obtain_dep ⟨Q,via'⟩ := pre_exists Z P h Y
    obtain_dep ⟨q,_,qq⟩ := cm.1 _ (pre_clopen Z adm.1.1 adm.1.2.2.2.1 (cm.2 _ _ yy).1 via')
    exact (comp _ _).mpr ⟨q,se _ _ _ _ via' yy qq,pe _ _ _ _ (chart_pre Z chart pre via') qq xx⟩
  intro y hy
  constructor
  · intro yz
    obtain_dep ⟨v,yv,vz⟩ := (comp _ _).mp yz
    have m := (null _ (sh.function.output_mem_of_pairMember yv)).mp vz
    obtain ⟨d,cut⟩ := ba.meet _ _ hy hr
    obtain_dep ⟨t,_,dt⟩ := sh.function.2.2 _ cut.1
    have eq := (sh.meet _ _ _ _ _ _ yv rs dt cut).unique_l pairs ba.order m
    have dz := bj.1.2 _ _ _ (eq ▸ dt) sh.zero
    exact dz ▸ cut
  intro m
  obtain_dep ⟨v,hv,yv⟩ := sh.function.2.2 _ hy
  exact (comp _ _).mpr ⟨v,yv,(null _ hv).mpr (sh.meet _ _ _ _ _ _ yv rs sh.zero m)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
