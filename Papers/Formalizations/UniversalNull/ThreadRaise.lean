import Formalizations.UniversalNull.StageThread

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

theoremₛ pass_raise (hj : M.mem j θ) (ij : M.mem i j) (hk : M.mem k θ)
    (a : PriceLink_d M A i j f L) (pq : ent p q L) (px : Passage_d M A i k p x) :
    Passage_d M A j k q x := by
  have hi := line.1.transitive _ hj _ ij
  obtain_dep ⟨D,V,e,_⟩ := endpoints _ hi
  obtain_dep ⟨U,T,u,_⟩ := endpoints _ hj
  have sec := (chain_link Z line hj ij e u a).2
  rcases line.1.compare_eq_l Z.1 hj hk with rfl | jk | kj
  · have eq := sec.1.1.2 _ _ _ pq ((pass_link Z line hj ij a).1.mp px)
    exact .inl ⟨rfl,eq⟩
  · have ik := (line.1.mem hk).transitive _ jk _ ij
    obtain_dep ⟨g,I,b'⟩ := bond _ hk _ jk
    obtain_dep ⟨h,J,c'⟩ := bond _ hk _ ik
    obtain_dep ⟨r,pr,rx⟩ := ((triples _ hk _ jk _ ij _ _ _ _ _ _ a b' c').2 _ _).mp
      ((pass_link Z line hk ik c').1.mp px)
    obtain rfl := sec.1.1.2 _ _ _ pq pr
    exact (pass_link Z line hk jk b').1.mpr rx
  rcases (line.1.mem hj).compare_eq_l Z.1 ij kj with rfl | ik | ki
  · obtain rfl := (pass_eq Z line e e px).2.2
    exact (pass_link Z line hj ij a).2.mpr (sec.2.1 _ _ pq)
  · obtain_dep ⟨g,I,b'⟩ := bond _ hk _ ik
    obtain_dep ⟨h,J,c'⟩ := bond _ hj _ kj
    obtain_dep ⟨r,pr,rq⟩ := ((triples _ hj _ kj _ ik _ _ _ _ _ _ b' c' a).2 _ _).mp pq
    obtain_dep ⟨_,_,v,_⟩ := endpoints _ hk
    obtain rfl := (chain_link Z line hk ik e v b').2.1.1.2 _ _ _ pr ((pass_link Z line hk ik b').1.mp px)
    exact (pass_link Z line hj kj c').2.mpr ((chain_link Z line hj kj v u c').2.2.1 _ _ rq)
  obtain_dep ⟨g,I,b'⟩ := bond _ hi _ ki
  obtain_dep ⟨h,J,c'⟩ := bond _ hj _ kj
  exact (pass_link Z line hj kj c').2.mpr (((triples _ hj _ ij _ ki _ _ _ _ _ _ b' a c').1 _ _).mpr
    ⟨p,sec.2.1 _ _ pq,(pass_link Z line hi ki b').2.mp px⟩)

theoremₛ thread_raise (hj : M.mem j θ) (ij : M.mem i j)
    (a : PriceLink_d M A i j f L) (pq : ent p q L) (x0 : StageThread_d pairs θ A i p x) :
    StageThread_d pairs θ A j q x := by
  refine ⟨x0.1,?_⟩
  intro k r
  refine (x0.2 _ _).trans ⟨fun ⟨hk,pr⟩ => ⟨hk,pass_raise Z line hj ij hk a pq pr⟩,?_⟩
  rintro ⟨hk,qr⟩
  obtain_dep ⟨s,ks⟩ := thread_value Z x0 hk
  have ps := ((x0.2 _ _).mp ks).2
  obtain rfl := pass_unique Z line hj hk qr (pass_raise Z line hj ij hk a pq ps)
  exact ⟨hk,ps⟩

theoremₛ thread_down (hj : M.mem j θ) (ij : M.mem i j) (hi' : M.mem k θ)
    (a : PriceLink_d M A i j f L) (x0 : StageThread_d pairs θ A k r x)
    (ix : ent i p x) (jx : ent j q x) : ent q p f := by
  rcases line.1.compare_eq_l Z.1 hi' hj with rfl | kj | jk
  · obtain_dep ⟨_,_,u,_⟩ := endpoints _ hi'
    obtain rfl := (pass_eq Z line u u ((x0.2 _ _).mp jx).2).2.2
    exact (pass_link Z line hi' ij a).2.mp ((x0.2 _ _).mp ix).2
  · obtain_dep ⟨g,I,b'⟩ := bond _ hj _ kj
    have rq := (pass_link Z line hj kj b').1.mp ((x0.2 _ _).mp jx).2
    exact (pass_link Z line hj ij a).2.mp (((thread_raise Z line hj kj b' rq x0).2 _ _).mp ix).2
  have ik := (line.1.mem hi').transitive _ jk _ ij
  obtain_dep ⟨g,I,b'⟩ := bond _ hi' _ jk
  obtain_dep ⟨h,J,c'⟩ := bond _ hi' _ ik
  obtain_dep ⟨s,rs,sp⟩ := ((triples _ hi' _ jk _ ij _ _ _ _ _ _ a b' c').1 _ _).mp
    ((pass_link Z line hi' ik c').2.mp ((x0.2 _ _).mp ix).2)
  obtain_dep ⟨_,_,u,_⟩ := endpoints _ hj
  obtain_dep ⟨_,_,v,_⟩ := endpoints _ hi'
  obtain rfl := (chain_link Z line hi' jk u v b').1.1.1.2 _ _ _ rs
    ((pass_link Z line hi' jk b').2.mp ((x0.2 _ _).mp jx).2)
  exact sp

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
