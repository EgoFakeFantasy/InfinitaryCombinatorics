import Formalizations.UniversalNull.LimitGeneration
import Formalizations.UniversalNull.SectionFloor
import Formalizations.UniversalNull.FixedClosed

/-! The fixed parts of all the old positive stages are dense in the fixed algebra of the completed limit. -/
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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}
variable (high : ThreadLimit_d pairs θ E A X R)
    (up : OpenPart_d pairs X R K₀ V₀ z₀ X₀ R₀ Φ)
    (upper : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M E i D V → BooleanStage_d pairs D V)
open Support
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : M.Domain}
variable (gens : ∀ F, M.mem F S → ChainAut_d pairs θ E A F)
    (act : LimitAction_d pairs w θ A X R K₀ V₀ S Λ G U)

variable (M : Structure.{u}) in
set_predicate FixedAt_d / fixedAt_m (S i p) in M :=
  ⟪∀ F ∈ S, ∀ f, entry_sat_l(i,f,F) → entry_sat_l(p,p,f)⟫

include line high up upper gens act

theoremₛ fixed_at_leg (hi : M.mem i θ) (a : CompletedLeg_d pairs θ E A X X₀ Φ i L)
    (px : ent p x L) : FixedAt_d M S i p ↔ M.mem x U := by
  obtain_dep ⟨D,V,e,_⟩ := endpoints _ hi
  obtain_dep ⟨k,pr,sec⟩ := completed_leg_section Z line high up upper hi e a
  have hx := ((up.2.2.1.1 _).mp (sec.1.output_mem_of_pairMember px)).1
  have test := act.2.2.2.2.2
  constructor
  · intro fix
    refine (test x).mpr ⟨hx,?_⟩
    intro F g fg
    obtain ⟨hf,m⟩ := (act.2.1 _ _).mp fg
    obtain_dep ⟨f,fi⟩ := (gens _ hf).1.2.1 _ hi
    exact completed_leg_motion Z up hi fi a m _ _ _ _ (fix _ hf _ fi) px px
  intro xu F hf f fi
  obtain_dep ⟨g,hg,fg⟩ := act.1.2.2 _ hf
  have eq := completed_leg_motion Z up hi fi a ((act.2.1 _ _).mp fg).2
  have af := (gens _ hf).2 _ hi _ _ _ e fi
  obtain_dep ⟨q,pq⟩ := af.total _ (sec.1.input_mem_of_pairMember px)
  obtain_dep ⟨t,_,qt⟩ := sec.1.2.2 _ (af.domain _ _ pq).2
  obtain rfl := (act.2.2.2.1.1 _ hg).functional _ _ _ (eq _ _ _ _ pq px qt)
    (((test _).mp xu).2 _ _ fg)
  exact pr.1.1.2
    _ _ _ (sec.2.1 _ _ qt) (sec.2.1 _ _ px) ▸ pq

theoremₛ fixed_leg_dense (hy : M.mem y X₀) (yu : M.mem y U) :
    ∃ i, M.mem i θ ∧ ∃ L p x, CompletedLeg_d pairs θ E A X X₀ Φ i L ∧
      FixedAt_d M S i p ∧ ent p x L ∧ M.mem x U ∧ ent x y R₀ := by
  obtain_dep ⟨i,hi,L,p,x,a,px,xy⟩ := completed_leg_dense Z line high up hy
  obtain_dep ⟨I,D,V,leg,e,_,comp⟩ := (show CompletedLeg_d pairs θ E A X X₀ Φ i L from a)
  obtain_dep ⟨K,J,o,alg,part⟩ := upper _ hi _ _ e
  obtain_dep ⟨k,pr,sec⟩ := leg_section Z line high hi e leg
  obtain_dep ⟨t,pt,tx⟩ := (comp _ _).mp px
  obtain ⟨yk,fix⟩ := (act.2.2.2.2.2 _).mp yu
  have ty := (open_part_le Z up tx yk).mp ((up.2.2.1.2 _ _).mp xy).2.2
  obtain_dep ⟨q,v,qv,vy,max⟩ := section_floor Z (part_order Z alg (fun _ h => h) part)
    pr sec ((up.1.1 _).mp yk) alg part pt ty
  have fq : FixedAt_d M S i q := by
    intro F hf f fi
    obtain_dep ⟨g,_,fg⟩ := act.1.2.2 _ hf
    obtain_dep ⟨h,onX,_,_,read⟩ := ((act.2.1 _ _).mp fg).2
    exact floor_fixed Z sec alg part qv vy max ((gens _ hf).2 _ hi _ _ _ e fi)
      fun _ _ _ _ rs ru st => read _ _ _ _ (equivariant_leg Z onX hi fi leg _ _ _ _ rs ru st)
        (fix _ _ fg)
  obtain_dep ⟨u,hu,vu⟩ := up.2.2.2.1.2.2 _ (sec.1.output_mem_of_pairMember qv)
  have qu := (comp _ _).mpr ⟨v,qv,vu⟩
  exact ⟨i,hi,L,q,u,a,fq,qu,(fixed_at_leg Z line high up upper gens act hi a qu).mp fq,
    (up.2.2.1.2 _ _).mpr ⟨hu,hy,(open_part_le Z up vu yk).mpr vy⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
