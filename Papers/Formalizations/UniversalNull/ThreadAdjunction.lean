import Formalizations.UniversalNull.ThreadMap
import Formalizations.UniversalNull.FlatColumns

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

variable (proj : ∀ i, M.mem i θ → ∀ D V U T f, OrderAt_d M E i D V → OrderAt_d M B i U T →
    ent i f F → Projection_d pairs D V U T f) (limitMap : ThreadMap_d pairs θ A G F X Y h)
variable (splits : ChainMaps_d pairs θ B G E A H)
    (sec : ∀ i, M.mem i θ → ∀ D V U T f g, OrderAt_d M E i D V → OrderAt_d M B i U T →
      ent i f F → ent i g H → Section_d pairs D V U T f g)
    (limitSec : ThreadMap_d pairs θ G A H Y X l)

include line baseLine maps threads baseSet ord lowOrd proj limitMap splits sec limitSec in
theoremₛ thread_map_section : Section_d pairs X R Y S h l := by
  refine ⟨limitSec.1,?_,?_⟩
  · intro y x yx
    obtain_dep ⟨i,hi,p,⟨U,T,u,hp⟩,ty⟩ := (baseSet _).mp (limitSec.1.input_mem_of_pairMember yx)
    obtain_dep ⟨_,_,e,_⟩ := endpoints _ hi
    obtain_dep ⟨f,fi⟩ := maps.2.1 _ hi
    obtain_dep ⟨g,gi⟩ := splits.2.1 _ hi
    have s := sec _ hi _ _ _ _ _ _ e u fi gi
    obtain_dep ⟨q,_,pq⟩ := s.1.2.2 _ hp
    have tx := limitSec.2 _ hi _ _ _ _ _ gi pq yx ty
    obtain_dep ⟨z,_,xz⟩ := limitMap.1.2.2 _ (limitSec.1.output_mem_of_pairMember yx)
    obtain rfl := thread_unique Z ty (limitMap.2 _ hi _ _ _ _ _ fi (s.2.1 _ _ pq) xz tx)
    exact xz
  intro x y z t xy zt
  have hx := limitMap.1.input_mem_of_pairMember xy
  have hz := limitSec.1.input_mem_of_pairMember zt
  obtain_dep ⟨i,hi,p,q,⟨D,V,e,hp⟩,⟨U,T,u,hq⟩,tx,tz⟩ := align_threads Z line baseLine threads baseSet hx hz
  obtain_dep ⟨f,fi⟩ := maps.2.1 _ hi
  obtain_dep ⟨g,gi⟩ := splits.2.1 _ hi
  have s := sec _ hi _ _ _ _ _ _ e u fi gi
  obtain_dep ⟨r,hr,pr⟩ := (proj _ hi _ _ _ _ _ e u fi).1.2.2 _ hp
  obtain_dep ⟨a,ha,qa⟩ := s.1.2.2 _ hq
  have ty := limitMap.2 _ hi _ _ _ _ _ fi pr xy tx
  have tt := limitSec.2 _ hi _ _ _ _ _ gi qa zt tz
  exact (thread_below Z line threads ord hi e hx (thread_base Z hi tx) ha tt).trans
    ((s.2.2 _ _ _ _ pr qa).trans
      (thread_below Z baseLine baseSet lowOrd hi u (limitMap.1.output_mem_of_pairMember xy)
        (thread_base Z hi ty) hq tz).symm)

include baseLine threads limitMap in
theoremₛ thread_map_triangle (second : ThreadMap_d pairs θ G J H Y W l)
    (third : ThreadMap_d pairs θ A J K X W m)
    (comp : ∀ i, M.mem i θ → ∀ f g k, ent i f F → ent i g H → ent i k K → Composite_d M f g k)
    (lastLine : OrderChain_d pairs θ O J)
    (one : ChainMaps_d pairs θ E A B G F) (two : ChainMaps_d pairs θ B G O J H)
    (three : ChainMaps_d pairs θ E A O J K) : Composite_d M h l m := by
  apply compose_on_points Z limitMap.1 second.1 third.1
  intro x y z xy yz
  obtain_dep ⟨i,hi,p,⟨D,V,e,hp⟩,tx⟩ := (threads _).mp (limitMap.1.input_mem_of_pairMember xy)
  obtain_dep ⟨_,_,u,_⟩ := lowEnds _ hi
  obtain_dep ⟨_,_,v,_⟩ := lastLine.2.2.2.1 _ hi
  obtain_dep ⟨f,fi⟩ := one.2.1 _ hi
  obtain_dep ⟨g,gi⟩ := two.2.1 _ hi
  obtain_dep ⟨k,ki⟩ := three.2.1 _ hi
  obtain_dep ⟨q,hq,pq⟩ := (one.2.2.1 _ hi _ _ _ _ _ e u fi).2.2 _ hp
  obtain_dep ⟨r,_,qr⟩ := (two.2.2.1 _ hi _ _ _ _ _ u v gi).2.2 _ hq
  have ty := limitMap.2 _ hi _ _ _ _ _ fi pq xy tx
  have tz := second.2 _ hi _ _ _ _ _ gi qr yz ty
  obtain_dep ⟨a,_,xa⟩ := third.1.2.2 _ (limitMap.1.input_mem_of_pairMember xy)
  have pr := (comp _ hi _ _ _ fi gi ki p r).mpr ⟨q,pq,qr⟩
  obtain rfl := thread_unique Z tz (third.2 _ hi _ _ _ _ _ ki pr xa tx)
  exact xa

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
