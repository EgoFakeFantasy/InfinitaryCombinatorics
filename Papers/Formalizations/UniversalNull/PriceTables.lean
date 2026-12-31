import Formalizations.UniversalNull.ThreadLeg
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
variable {Δ Γ Λ Φ Ψ Ξ Θ : M.Domain}
variable (tops : SingleRow_d M H)
    (issued : ∀ i, M.mem i θ → ∃ b, ent i b H)

section
variable (M : Structure.{u})

set_predicate VertexCode_d / vertexCode_m (D V b C S f v) in M :=
  ⟪∃ x y p q, kpair_sat_l(v,x,y) ∧ kpair_sat_l(x,p,b) ∧ kpair_sat_l(p,D,V) ∧
    kpair_sat_l(y,q,f) ∧ kpair_sat_l(q,C,S)⟫

set_predicate StackEntry_d / stackEntry_m (E B F H i D V b C S f) in M :=
  ⟪orderAt_sat_l(B,i,D,V) ∧ entry_sat_l(i,b,H) ∧ orderAt_sat_l(E,i,C,S) ∧ entry_sat_l(i,f,F)⟫

set_predicate StackLevel_d / stackLevel_m (E B F H i v) in M :=
  ⟪∃ D V b C S f, StackEntry_d(E,B,F,H,i,D,V,b,C,S,f) ∧ VertexCode_d(D,V,b,C,S,f,v)⟫

set_predicate StackLink_d / stackLink_m (A G i j L I) in M :=
  ⟪(∃ g, priceLink_sat_l(G,i,j,g,L)) ∧ ∃ a, priceLink_sat_l(A,i,j,a,I)⟫

set_predicate StackBond_d / stackBond_m (A G x y) in M :=
  ⟪∃ i j L I, kpair_sat_l(x,i,j) ∧ StackLink_d(A,G,i,j,L,I) ∧ kpair_sat_l(y,L,I)⟫
end

include Z in
theoremₛ vertex_code (D V b C S f : M.Domain) : ∃ v, VertexCode_d M D V b C S f v := by
  obtain_dep ⟨p,dv⟩ := (pairs).total D V
  obtain_dep ⟨q,cs⟩ := (pairs).total C S
  obtain_dep ⟨x,pb⟩ := (pairs).total p b
  obtain_dep ⟨y,qf⟩ := (pairs).total q f
  obtain_dep ⟨v,xy⟩ := (pairs).total x y
  exact ⟨v,x,y,p,q,xy,pb,dv,qf,cs⟩

include Z in
theoremₛ vertex_code_unique (a : VertexCode_d M D V b C S f x) (b' : VertexCode_d M D V b C S f y) :
    x = y := by
  obtain_dep ⟨_,_,_,_,xy,pb,dv,qf,cs⟩ := a
  obtain_dep ⟨_,_,_,_,xy',pb',dv',qf',cs'⟩ := b'
  obtain rfl := kpair_unique_l M Z.1 dv dv'
  obtain rfl := kpair_unique_l M Z.1 cs cs'
  obtain rfl := kpair_unique_l M Z.1 pb pb'
  obtain rfl := kpair_unique_l M Z.1 qf qf'
  exact kpair_unique_l M Z.1 xy xy'

theoremₛ level_from_code (iv : ent i v Δ) (packed : VertexCode_d M D V b C S f v) :
    PriceLevel_d M Δ i D V b C S f := by
  obtain_dep ⟨x,y,p,q,a⟩ := packed
  exact ⟨v,x,y,p,q,iv,a⟩

include line baseLine maps issued in
theoremₛ choose_stack (hi : M.mem i θ) : ∃ D V b C S f, StackEntry_d M E B F H i D V b C S f := by
  obtain_dep ⟨D,V,d,_⟩ := lowEnds _ hi
  obtain_dep ⟨C,S,e,_⟩ := endpoints _ hi
  obtain_dep ⟨b,ib⟩ := issued _ hi
  obtain_dep ⟨f,fi⟩ := maps.2.1 _ hi
  exact ⟨D,V,b,C,S,f,d,ib,e,fi⟩

include line baseLine maps tops in
theoremₛ stack_unique (a : StackLevel_d M E B F H i x) (b' : StackLevel_d M E B F H i y) : x = y := by
  obtain_dep ⟨_,_,_,_,_,_,⟨d,ib,e,fi⟩,vx⟩ := a
  obtain_dep ⟨_,_,_,_,_,_,⟨u,ic,o,gi⟩,vy⟩ := b'
  obtain ⟨rfl,rfl⟩ := same_order_at Z baseLine d u
  obtain ⟨rfl,rfl⟩ := same_order_at Z line e o
  obtain rfl := maps.1 _ _ _ fi gi
  obtain rfl := tops _ _ _ ib ic
  exact vertex_code_unique Z vx vy

include line baseLine in
theoremₛ choose_link (hj : M.mem j θ) (ij : M.mem i j) : ∃ L I, StackLink_d M A G i j L I := by
  obtain_dep ⟨g,L,a⟩ := lowBond _ hj _ ij
  obtain_dep ⟨f,I,b'⟩ := bond _ hj _ ij
  exact ⟨L,I,⟨g,a⟩,f,b'⟩

include line baseLine in
theoremₛ stack_bond_unique (a : StackBond_d M A G x y) (b' : StackBond_d M A G x z) : y = z := by
  obtain_dep ⟨_,_,_,_,ij,⟨⟨_,g⟩,_,f⟩,li⟩ := a
  obtain_dep ⟨_,_,_,_,ij',⟨⟨_,g'⟩,_,f'⟩,li'⟩ := b'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ij ij'
  obtain ⟨rfl,rfl⟩ := same_link Z baseLine.2.2.1 g g'
  obtain ⟨rfl,rfl⟩ := same_link Z line.2.2.1 f f'
  exact kpair_unique_l M Z.1 li li'

include Z in
theoremₛ succ_cases (suc : M.SuccessorOf η θ) (hi : M.mem i η) : M.mem i θ ∨ i = θ := by
  rcases (suc _).mp hi with lt | eq
  · exact .inl lt
  exact .inr (Z.1.eq_of_same_members _ _ eq)

include line baseLine maps tops issued in
theoremₛ terminal_levels (suc : M.SuccessorOf η θ) (Y T c X R h : M.Domain) :
    ∃ Δ, SingleRow_d M Δ ∧ PriceLevel_d M Δ θ Y T c X R h ∧
      ∀ i, M.mem i θ → ∀ D V b C S f, StackEntry_d M E B F H i D V b C S f →
        PriceLevel_d M Δ i D V b C S f := by
  obtain_dep ⟨v,last⟩ := vertex_code Z Y T c X R h
  obtainₛ U,im,Δ,ff,read := ⟪i ∈ η ↦ u | (i ∈ θ ∧ stackLevel_sat_l(E,B,F,H,i,u)) ∨
    (i = θ ∧ u = v)⟫ using pairs
  case total =>
    intro i hi
    rcases succ_cases Z suc hi with lt | eq
    · obtain_dep ⟨D,V,b,C,S,f,d⟩ := choose_stack Z line baseLine maps issued lt
      obtain_dep ⟨u,code⟩ := vertex_code Z D V b C S f
      exact ⟨u,.inl ⟨lt,D,V,b,C,S,f,d,code⟩⟩
    exact ⟨v,.inr ⟨eq,rfl⟩⟩
  case unique =>
    rintro i _ x y (⟨hi,a⟩ | ⟨hi,rfl⟩) (⟨hj,b'⟩ | ⟨hj,rfl⟩)
    · exact stack_unique Z line baseLine maps tops a b'
    · exact (proper Z hi hj).elim
    · exact (proper Z hj hi).elim
    exact rfl
  have endpt := (read θ v).mpr ⟨suc.predecessor_mem,.inr ⟨rfl,rfl⟩⟩
  refine ⟨Δ,ff.1.2,level_from_code endpt last,?_⟩
  intro i hi D V b C S f a
  obtain_dep ⟨u,code⟩ := vertex_code Z D V b C S f
  exact level_from_code ((read _ _).mpr ⟨(suc i).mpr (.inl hi),.inl ⟨hi,D,V,b,C,S,f,a,code⟩⟩) code

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
