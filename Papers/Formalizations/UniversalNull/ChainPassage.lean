import Formalizations.UniversalNull.OrderChain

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

include line

theoremₛ pass_eq (e : OrderAt_d M E i D V) (u : OrderAt_d M E i U T)
    (a : Passage_d M A i i p q) : D = U ∧ V = T ∧ p = q := by
  obtain ⟨rfl,rfl⟩ := same_order_at Z line e u
  refine ⟨rfl,rfl,?_⟩
  rcases a with ⟨_,r⟩ | ⟨ii,_⟩ | ⟨ii,_⟩
  · exact r
  · exact (proper Z ii rfl).elim
  · exact (proper Z ii rfl).elim

theoremₛ pass_link (hj : M.mem j θ) (ij : M.mem i j) (a : PriceLink_d M A i j f L) :
    (Passage_d M A i j p q ↔ ent p q L) ∧ (Passage_d M A j i p q ↔ ent p q f) := by
  have no (ji : M.mem j i) : False := proper Z ((line.1.mem hj).transitive _ ij _ ji) rfl
  constructor
  · refine ⟨?_,fun pq => .inr (.inl ⟨ij,f,L,a,pq⟩)⟩
    rintro (⟨eq,_⟩ | ⟨_,g,I,b',pq⟩ | ⟨ji,_⟩)
    · exact (proper Z ij eq).elim
    · obtain ⟨rfl,rfl⟩ := same_link Z line.2.2.1 a b'
      exact pq
    exact (no ji).elim
  refine ⟨?_,fun pq => .inr (.inr ⟨ij,f,L,a,pq⟩)⟩
  rintro (⟨eq,_⟩ | ⟨ji,_⟩ | ⟨_,g,I,b',pq⟩)
  · exact (proper Z ij eq.symm).elim
  · exact (no ji).elim
  obtain ⟨rfl,rfl⟩ := same_link Z line.2.2.1 a b'
  exact pq

theoremₛ pass_unique (hi : M.mem i θ) (hj : M.mem j θ)
    (a : Passage_d M A i j p q) (b' : Passage_d M A i j p r) : q = r := by
  obtain_dep ⟨D,V,e,_⟩ := endpoints _ hi
  obtain_dep ⟨U,T,u,_⟩ := endpoints _ hj
  rcases line.1.compare_eq_l Z.1 hi hj with rfl | ij | ji
  · exact (pass_eq Z line e e a).2.2.symm.trans (pass_eq Z line e e b').2.2
  · obtain_dep ⟨f,L,m⟩ := bond _ hj _ ij
    exact (chain_link Z line hj ij e u m).2.1.1.2 _ _ _
      ((pass_link Z line hj ij m).1.mp a) ((pass_link Z line hj ij m).1.mp b')
  obtain_dep ⟨f,L,m⟩ := bond _ hi _ ji
  exact (chain_link Z line hi ji u e m).1.1.1.2 _ _ _
    ((pass_link Z line hi ji m).2.mp a) ((pass_link Z line hi ji m).2.mp b')

theoremₛ pass_mono (hi : M.mem i θ) (hj : M.mem j θ)
    (e : OrderAt_d M E i D V) (u : OrderAt_d M E j U T)
    (a : Passage_d M A i j p x) (b' : Passage_d M A i j q y) (pq : ent p q V) : ent x y T := by
  rcases line.1.compare_eq_l Z.1 hi hj with rfl | ij | ji
  · obtain ⟨rfl,rfl,rfl⟩ := pass_eq Z line e u a
    obtain rfl := (pass_eq Z line e e b').2.2
    exact pq
  · obtain_dep ⟨f,L,m⟩ := bond _ hj _ ij
    have sec := (chain_link Z line hj ij e u m).2
    exact (sec.2.2 _ _ _ _ (sec.2.1 _ _ ((pass_link Z line hj ij m).1.mp a))
      ((pass_link Z line hj ij m).1.mp b')).mpr pq
  obtain_dep ⟨f,L,m⟩ := bond _ hi _ ji
  exact (chain_link Z line hi ji u e m).1.2.2.1 _ _ _ _
    ((pass_link Z line hi ji m).2.mp a) ((pass_link Z line hi ji m).2.mp b') pq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
