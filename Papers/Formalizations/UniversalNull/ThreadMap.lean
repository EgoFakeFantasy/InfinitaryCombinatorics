import Formalizations.UniversalNull.ChainMaps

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
variable (baseLine : OrderChain_d pairs θ B G)
    (threads : ThreadUnion_d pairs θ E A X) (baseSet : ThreadUnion_d pairs θ B G Y)
    (ord : ThreadOrder_d M θ E X R) (lowOrd : ThreadOrder_d M θ B Y S)
local_alias "lowEnds" => baseLine.2.2.2.1
local_alias "lowBond" => baseLine.2.2.2.2.1
variable (maps : ChainMaps_d pairs θ E A B G F)

include line baseLine maps threads baseSet

theoremₛ make_thread_map : ∃ h, ThreadMap_d pairs θ A G F X Y h := by
  have bound (x y : M.Domain) (xy : ThreadImage_d pairs θ A G F x y) : M.mem y Y := by
    obtain_dep ⟨i,hi,f,p,q,fi,pq,_,ty⟩ := xy
    obtain_dep ⟨_,_,e,_⟩ := endpoints _ hi
    obtain_dep ⟨U,T,u,_⟩ := lowEnds _ hi
    have hq := (maps.2.2.1 _ hi _ _ _ _ _ e u fi).output_mem_of_pairMember pq
    exact (baseSet _).mpr ⟨i,hi,q,⟨U,T,u,hq⟩,ty⟩
  obtainₛ h,fh,read := ⟪x ∈ X ↦ y ∈ Y | threadImage_sat_l(θ,A,G,F,x,y)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨i,hi,p,⟨D,V,e,hp⟩,tx⟩ := (threads _).mp hx
    obtain_dep ⟨U,T,u,_⟩ := lowEnds _ hi
    obtain_dep ⟨f,fi⟩ := maps.2.1 _ hi
    obtain_dep ⟨q,hq,pq⟩ := (maps.2.2.1 _ hi _ _ _ _ _ e u fi).2.2 _ hp
    obtain_dep ⟨y,ty⟩ := make_thread Z baseLine hi ⟨U,T,u,hq⟩
    exact ⟨y,i,hi,f,p,q,fi,pq,tx,ty⟩
  case unique => exact fun _ _ _ _ => thread_image_unique Z line baseLine maps
  refine ⟨h,fh,?_⟩
  intro i hi f p q x y fi pq xy tx
  obtain_dep ⟨_,_,e,_⟩ := endpoints _ hi
  obtain_dep ⟨U,T,u,_⟩ := lowEnds _ hi
  have hq := (maps.2.2.1 _ hi _ _ _ _ _ e u fi).output_mem_of_pairMember pq
  obtain_dep ⟨z,tz⟩ := make_thread Z baseLine hi ⟨U,T,u,hq⟩
  obtain rfl := fh.1.2 _ _ _ xy ((read _ _).mpr ⟨fh.input_mem_of_pairMember xy,i,hi,f,p,q,fi,pq,tx,tz⟩)
  exact tz

variable (proj : ∀ i, M.mem i θ → ∀ D V U T f, OrderAt_d M E i D V → OrderAt_d M B i U T →
    ent i f F → Projection_d pairs D V U T f) (limitMap : ThreadMap_d pairs θ A G F X Y h)
include ord lowOrd proj limitMap

theoremₛ thread_map_projection : Projection_d pairs X R Y S h := by
  refine ⟨limitMap.1,?_,?_,?_⟩
  · intro y hy
    obtain_dep ⟨i,hi,q,⟨U,T,u,hq⟩,ty⟩ := (baseSet _).mp hy
    obtain_dep ⟨D,V,e,_⟩ := endpoints _ hi
    obtain_dep ⟨f,fi⟩ := maps.2.1 _ hi
    obtain_dep ⟨p,hp,pq⟩ := (proj _ hi _ _ _ _ _ e u fi).2.1 _ hq
    obtain_dep ⟨x,tx⟩ := make_thread Z line hi ⟨D,V,e,hp⟩
    have hx := (threads _).mpr ⟨i,hi,p,⟨D,V,e,hp⟩,tx⟩
    obtain_dep ⟨z,_,xz⟩ := limitMap.1.2.2 _ hx
    obtain rfl := thread_unique Z ty (limitMap.2 _ hi _ _ _ _ _ fi pq xz tx)
    exact ⟨x,hx,xz⟩
  · intro x y z t xz yt xy
    have hx := limitMap.1.input_mem_of_pairMember xz
    have hy := limitMap.1.input_mem_of_pairMember yt
    obtain_dep ⟨i,hi,p,q,⟨D,V,e,hp⟩,⟨_,_,d,hq⟩,tx,ty⟩ :=
      align_threads Z line line threads threads hx hy
    obtain ⟨rfl,rfl⟩ := same_order_at Z line e d
    obtain_dep ⟨U,T,u,_⟩ := lowEnds _ hi
    obtain_dep ⟨f,fi⟩ := maps.2.1 _ hi
    have pr := proj _ hi _ _ _ _ _ e u fi
    obtain_dep ⟨r,hr,pr'⟩ := pr.1.2.2 _ hp
    obtain_dep ⟨s,hs,qs⟩ := pr.1.2.2 _ hq
    have pq := ((ord _ _).mp xy).2.2 _ hi _ _ _ _ e (thread_base Z hi tx) (thread_base Z hi ty)
    exact thread_mono Z baseLine baseSet lowOrd hi u hr hs (limitMap.2 _ hi _ _ _ _ _ fi pr' xz tx)
      (limitMap.2 _ hi _ _ _ _ _ fi qs yt ty) (pr.2.2.1 _ _ _ _ pr' qs pq)
  intro x y xy z hz zy
  have hx := limitMap.1.input_mem_of_pairMember xy
  obtain_dep ⟨i,hi,p,q,⟨D,V,e,hp⟩,⟨U,T,u,hq⟩,tx,tz⟩ :=
    align_threads Z line baseLine threads baseSet hx hz
  obtain_dep ⟨f,fi⟩ := maps.2.1 _ hi
  have pr := proj _ hi _ _ _ _ _ e u fi
  obtain_dep ⟨r,_,pr'⟩ := pr.1.2.2 _ hp
  have ty := limitMap.2 _ hi _ _ _ _ _ fi pr' xy tx
  have qr := ((lowOrd _ _).mp zy).2.2 _ hi _ _ _ _ u (thread_base Z hi tz) (thread_base Z hi ty)
  obtain_dep ⟨s,hs,sp,sq⟩ := pr.2.2.2 _ _ pr' _ hq qr
  obtain_dep ⟨a,ta⟩ := make_thread Z line hi ⟨D,V,e,hs⟩
  have ha := (threads _).mpr ⟨i,hi,s,⟨D,V,e,hs⟩,ta⟩
  obtain_dep ⟨b,_,ab⟩ := limitMap.1.2.2 _ ha
  obtain rfl := thread_unique Z tz (limitMap.2 _ hi _ _ _ _ _ fi sq ab ta)
  exact ⟨a,ha,thread_mono Z line threads ord hi e hs hp ta tx sp,ab⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
