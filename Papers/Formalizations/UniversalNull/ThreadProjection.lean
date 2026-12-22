import Formalizations.UniversalNull.ThreadOrder

/-! A stronger coordinate lifts at a stage representing the given thread. No completeness or antisymmetry assumption is needed. -/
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
variable (threads : ThreadUnion_d pairs θ E A X)
variable (ord : ThreadOrder_d M θ E X R)

include line threads ord

theoremₛ thread_lift (hi : M.mem i θ) (e : OrderAt_d M E i D V) (hx : M.mem x X)
    (ip : ent i p x) (hq : M.mem q D) (qp : ent q p V) :
    ∃ y, M.mem y X ∧ ent y x R ∧ ent i q y := by
  obtain_dep ⟨j,hj,ij,r,⟨U,T,u,hr⟩,tx⟩ := later_thread Z line threads hi hx
  rcases ij with rfl | ij
  · obtain ⟨rfl,rfl⟩ := same_order_at Z line e u
    obtain rfl := coordinate_unique Z threads hx ip (thread_base Z hi tx)
    obtain_dep ⟨y,ty⟩ := make_thread Z line hi ⟨D,V,e,hq⟩
    exact ⟨y,(threads _).mpr ⟨i,hi,q,⟨D,V,e,hq⟩,ty⟩,thread_mono Z line threads ord hi e hq hr ty tx qp,
      thread_base Z hi ty⟩
  obtain_dep ⟨f,L,a⟩ := bond _ hj _ ij
  have pr := (chain_link Z line hj ij e u a).1
  have rp := (pass_link Z line hj ij a).2.mp ((tx.2 _ _).mp ip).2
  obtain_dep ⟨s,hs,sr,sq⟩ := pr.2.2.2 _ _ rp _ hq qp
  obtain_dep ⟨y,ty⟩ := make_thread Z line hj ⟨U,T,u,hs⟩
  exact ⟨y,(threads _).mpr ⟨j,hj,s,⟨U,T,u,hs⟩,ty⟩,thread_mono Z line threads ord hj u hs hr ty tx sr,
    (ty.2 _ _).mpr ⟨hi,(pass_link Z line hj ij a).2.mpr sq⟩⟩

theoremₛ thread_below (hi : M.mem i θ) (e : OrderAt_d M E i D V) (hx : M.mem x X)
    (ip : ent i p x) (hq : M.mem q D) (yt : StageThread_d pairs θ A i q y) :
    ent x y R ↔ ent p q V := by
  refine ⟨fun xy => ((ord _ _).mp xy).2.2 _ hi _ _ _ _ e ip (thread_base Z hi yt),?_⟩
  intro pq
  obtain_dep ⟨j,hj,ij,r,⟨U,T,u,hr⟩,tx⟩ := later_thread Z line threads hi hx
  rcases ij with rfl | ij
  · obtain ⟨rfl,rfl⟩ := same_order_at Z line e u
    obtain rfl := coordinate_unique Z threads hx ip (thread_base Z hi tx)
    exact thread_mono Z line threads ord hi e hr hq tx yt pq
  obtain_dep ⟨f,L,a⟩ := bond _ hj _ ij
  have sec := (chain_link Z line hj ij e u a).2
  have rp := (pass_link Z line hj ij a).2.mp ((tx.2 _ _).mp ip).2
  obtain_dep ⟨s,hs,qs⟩ := sec.1.2.2 _ hq
  exact thread_mono Z line threads ord hj u hr hs tx (thread_raise Z line hj ij a qs yt)
    ((sec.2.2 _ _ _ _ rp qs).mpr pq)

theoremₛ thread_projection (hi : M.mem i θ) (e : OrderAt_d M E i D V) :
    ∃ f L, Projection_d pairs X R D V f ∧ Section_d pairs X R D V f L ∧
      (∀ x p, ent x p f ↔ M.mem x X ∧ ent i p x) ∧
      (∀ p x, ent p x L ↔ M.mem p D ∧ StageThread_d pairs θ A i p x) := by
  obtainₛ f,ff,proj := ⟪x ∈ X ↦ p ∈ D | entry_sat_l(i,p,x)⟫ using pairs
  case total => exact fun _ hx => thread_at Z threads hx hi
  case unique => exact fun _ hx _ _ => coordinate_unique Z threads hx
  case bound => exact fun _ _ hx ip => coordinate_mem Z line threads hx e ip
  obtainₛ L,fl,sec := ⟪p ∈ D ↦ x ∈ X | stageThread_sat_l(θ,A,i,p,x)⟫ using pairs
  case total => exact fun _ hp => make_thread Z line hi ⟨D,V,e,hp⟩
  case unique => exact fun _ _ _ _ => thread_unique Z
  case bound => exact fun p x hp tx => (threads _).mpr ⟨i,hi,p,⟨D,V,e,hp⟩,tx⟩
  have inv p x (px : ent p x L) : ent x p f :=
    (proj _ _).mpr ⟨fl.output_mem_of_pairMember px,thread_base Z hi ((sec _ _).mp px).2⟩
  refine ⟨f,L,⟨ff,?_,?_,?_⟩,⟨fl,inv,?_⟩,proj,sec⟩
  · intro p hp
    obtain_dep ⟨x,hx,px⟩ := fl.2.2 _ hp
    exact ⟨x,hx,inv _ _ px⟩
  · intro x y p q xp yq xy
    exact ((ord _ _).mp xy).2.2 _ hi _ _ _ _ e ((proj _ _).mp xp).2 ((proj _ _).mp yq).2
  · intro x p xp q hq qp
    obtain_dep ⟨hx,ip⟩ := (proj _ _).mp xp
    obtain_dep ⟨y,hy,yx,iq⟩ := thread_lift Z line threads ord hi e hx ip hq qp
    exact ⟨y,hy,yx,(proj _ _).mpr ⟨hy,iq⟩⟩
  intro x p q y xp qy
  obtain_dep ⟨hx,ip⟩ := (proj _ _).mp xp
  obtain_dep ⟨hq,yt⟩ := (sec _ _).mp qy
  exact thread_below Z line threads ord hi e hx ip hq yt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
