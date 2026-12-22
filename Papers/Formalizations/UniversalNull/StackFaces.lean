import Formalizations.UniversalNull.PriceLegs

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
variable (legs : SingleRow_d M J)
    (foot : ∀ i, M.mem i θ → ∃ L I, PriceLeg_d M J i L I)
variable (crown : ∀ i, M.mem i θ → ∀ D V b, OrderAt_d M B i D V → ent i b H →
    M.mem b D ∧ ∀ p, M.mem p D → ent p b V)
    (proj : ∀ i, M.mem i θ → ∀ D V U T f, OrderAt_d M E i D V → OrderAt_d M B i U T →
      ent i f F → Projection_d pairs D V U T f)
    (steps : ∀ j, M.mem j θ → ∀ i, M.mem i j → M.SuccessorOf j i →
      ∀ D V b C S f U T c X R h L I, StackEntry_d M E B F H i D V b C S f →
      StackEntry_d M E B F H j U T c X R h → StackLink_d M A G i j L I →
      StateSquare_d M w D V b C S f U T c X R h L I)
    (cont : ∀ k, M.mem k θ → (∃ i, M.mem i k) → (∀ j, M.mem j k → ∃ i, M.mem i k ∧ M.mem j i) →
      ∀ X R, OrderAt_d M E k X R → ∀ y, M.mem y X → ∃ x, M.mem x X ∧
      ∃ i, M.mem i k ∧ ∃ g I p, PriceLink_d M A i k g I ∧ ent p x I ∧ ent x y R)

include line baseLine crown proj in
theoremₛ stack_vertex (hi : M.mem i θ) (a : StackEntry_d M E B F H i D V b C S f) :
    PricedVertex_d pairs D V b C S f :=
  ⟨chain_order Z baseLine hi a.1,(crown _ hi _ _ _ a.1 a.2.1).1,(crown _ hi _ _ _ a.1 a.2.1).2,
    proj _ hi _ _ _ _ _ a.2.2.1 a.1 a.2.2.2,chain_order Z line hi a.2.2.1⟩

include line baseLine maps crown proj in
theoremₛ stack_face (hj : M.mem j θ) (ij : M.mem i j)
    (a : StackEntry_d M E B F H i D V b C S f) (d : StackEntry_d M E B F H j U T c X R h)
    (link : StackLink_d M A G i j L I) : LimitFace_d pairs D V b C S f U T X R h L I := by
  obtain_dep ⟨⟨g,bottom⟩,l,above⟩ := link
  have hi := line.1.transitive _ hj _ ij
  obtain_dep ⟨od,hb,top,pr,oc⟩ := stack_vertex Z line baseLine crown proj hi a
  refine ⟨od,oc,pr,hb,top,⟨g,chain_link Z baseLine hj ij a.1 d.1 bottom⟩,
    ⟨l,chain_link Z line hj ij a.2.2.1 d.2.2.1 above⟩,?_⟩
  intro p x r s px pr xs
  exact (pass_link Z baseLine hj ij bottom).1.mp (maps.2.2.2 _ hj _ ij _ _ _ _ _ _ a.2.2.2
    d.2.2.2 pr xs ((pass_link Z line hj ij above).1.mpr px))

include line baseLine in
theoremₛ stack_composite (hk : M.mem k θ) (jk : M.mem j k) (ij : M.mem i j)
    (a : StackLink_d M A G i j L I) (d : StackLink_d M A G j k O N) (v : StackLink_d M A G i k W K) :
    Composite_d M L O W ∧ Composite_d M I N K := by
  obtain_dep ⟨⟨_,l⟩,_,u⟩ := a
  obtain_dep ⟨⟨_,l'⟩,_,u'⟩ := d
  obtain_dep ⟨⟨_,l''⟩,_,u''⟩ := v
  exact ⟨(baseLine.2.2.2.2.2.2 _ hk _ jk _ ij _ _ _ _ _ _ l l' l'').2,
    (triples _ hk _ jk _ ij _ _ _ _ _ _ u u' u'').2⟩

variable (uniqueV : SingleRow_d M Δ)
    (oldV : ∀ i, M.mem i θ → ∀ D V b C S f, StackEntry_d M E B F H i D V b C S f →
      PriceLevel_d M Δ i D V b C S f)
    (uniqueA : SingleRow_d M Γ)
    (oldA : ∀ j, M.mem j θ → ∀ i, M.mem i j → ∀ L I, StackLink_d M A G i j L I → PriceLink_d M Γ i j L I)

include line baseLine maps issued uniqueV oldV in
theoremₛ stack_read (hi : M.mem i θ) (a : PriceLevel_d M Δ i D V b C S f) :
    StackEntry_d M E B F H i D V b C S f := by
  obtain_dep ⟨_,_,_,_,_,_,v⟩ := choose_stack Z line baseLine maps issued hi
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := same_level uniqueV a (oldV _ hi _ _ _ _ _ _ v)
  exact v

include line baseLine uniqueA oldA in
theoremₛ stack_link_read (hj : M.mem j θ) (ij : M.mem i j) (a : PriceLink_d M Γ i j L I) :
    StackLink_d M A G i j L I := by
  obtain_dep ⟨_,_,v⟩ := choose_link Z line baseLine hj ij
  obtain ⟨rfl,rfl⟩ := same_link Z uniqueA a (oldA _ hj _ ij _ _ v)
  exact v

include baseLine cont in
theoremₛ stack_dense (hk : M.mem k θ) (ne : ∃ i, M.mem i k) (lim : ∀ j, M.mem j k → ∃ i, M.mem i k ∧ M.mem j i)
    (e : OrderAt_d M E k X R) (hy : M.mem y X) :
    ∃ x, M.mem x X ∧ ∃ i, M.mem i k ∧ ∃ L I p, StackLink_d M A G i k L I ∧ ent p x I ∧ ent x y R := by
  obtain_dep ⟨x,hx,i,ik,g,I,p,b',px,xy⟩ := cont _ hk ne lim _ _ e _ hy
  obtain_dep ⟨f,L,l⟩ := lowBond _ hk _ ik
  exact ⟨x,hx,i,ik,L,I,p,⟨⟨f,l⟩,g,b'⟩,px,xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
