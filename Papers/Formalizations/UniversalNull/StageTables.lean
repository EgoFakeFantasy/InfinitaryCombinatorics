import Formalizations.UniversalNull.StageSteps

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (inh : ∀ i, M.mem i I → ∃ x, M.mem x a ∧ ent i x J)
    (domain : ∀ p, M.mem p B ↔ ∃ i, M.mem i I ∧ ∃ x, M.mem x a ∧ ent i x J ∧ KPair_d M p i x)
variable (bij : M.IsSetBijectionFromTo pairs K I D)
    (hit : ∀ i d, ent i d K ↔ M.mem i I ∧ StageIndex_d M d B i)
variable (ord : fn O I W) (name : fn H I U)
    (someName : ∀ i x h, ent i h H → M.mem x a → ent i x J →
      ∃ r, M.mem r c ∧ ent x r h)
    (oneName : ∀ i x y h r, ent i h H → M.mem x a → M.mem y a →
      ent i x J → ent i y J → ent x r h → ent y r h → x = y)

include domain bij hit name someName oneName in
theoremₛ index_names :
    ∃ N, NamedPoints_d M D N ∧
      ∀ i h p x, ent i h H → M.mem p B → KPair_d M p i x →
        ∀ r, ent p r N ↔ M.mem r c ∧ ent x r h := by
  obtainₛ X,un := ⟪B ∪ c⟫
  obtainₛ N,_gr,rule := ⟪p,r ∈ X | p ∈ B ∧ r ∈ c ∧ ∃ i x h,
    entry_sat_l(i,h,H) ∧ kpair_sat_l(p,i,x) ∧ entry_sat_l(x,r,h)⟫ using pairs
  have law i h p x (ih : ent i h H) (hp : M.mem p B) (px : KPair_d M p i x) r :
      ent p r N ↔ M.mem r c ∧ ent x r h := by
    refine (rule _ _).trans ⟨?_,fun ⟨hr,xr⟩ => ⟨(un _).mpr (.inl hp),
      (un _).mpr (.inr hr),hp,hr,i,x,h,ih,px,xr⟩⟩
    rintro ⟨_,_,_,hr,j,y,g,jg,py,yr⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M px py
    obtain rfl := name.1.2 _ _ _ ih jg
    exact ⟨hr,yr⟩
  refine ⟨N,⟨?_,?_⟩,law⟩
  · intro d hd p hp
    obtain_dep ⟨i,hi,id'⟩ := bij.2 _ hd
    obtain_dep ⟨h,_,ih⟩ := name.2.2 _ hi
    obtain_dep ⟨x,hx,ix,px⟩ := indexed_serial domain hit id' hp
    obtain_dep ⟨r,hr,xr⟩ := someName _ _ _ ih hx ix
    exact ⟨r,(law _ _ _ _ ih ((indexed_point hit id' px).mp hp) px _).mpr ⟨hr,xr⟩⟩
  intro d hd p hp q hq r pr qr
  obtain_dep ⟨i,hi,id'⟩ := bij.2 _ hd
  obtain_dep ⟨h,_,ih⟩ := name.2.2 _ hi
  obtain_dep ⟨x,hx,ix,px⟩ := indexed_serial domain hit id' hp
  obtain_dep ⟨y,hy,iy,qy⟩ := indexed_serial domain hit id' hq
  have xr := ((law _ _ _ _ ih ((indexed_point hit id' px).mp hp) px _).mp pr).2
  have yr := ((law _ _ _ _ ih ((indexed_point hit id' qy).mp hq) qy _).mp qr).2
  obtain rfl := oneName _ _ _ _ _ ih hx hy ix iy xr yr
  exact (pairs).unique px qy

include hit ord in
theoremₛ index_order :
    ∃ V, (∀ i v p q x y, ent i v O → M.mem p B → M.mem q B →
      KPair_d M p i x → KPair_d M q i y → (ent p q V ↔ ent x y v)) ∧
      ∀ i d p q, ent i d K → M.mem p d → ent p q V → M.mem q d := by
  obtainₛ V,_gr,rule := ⟪p,q ∈ B | ∃ i v x y, entry_sat_l(i,v,O) ∧
    kpair_sat_l(p,i,x) ∧ kpair_sat_l(q,i,y) ∧ entry_sat_l(x,y,v)⟫ using pairs
  refine ⟨V,?_,?_⟩
  · intro i v p q x y iv hp hq px qy
    refine (rule _ _).trans ⟨?_,fun xy => ⟨hp,hq,i,v,x,y,iv,px,qy,xy⟩⟩
    rintro ⟨_,_,j,u,s,t,ju,ps,qt,st⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M px ps
    obtain rfl := (kpair_injective_l M qy qt).2
    obtain rfl := ord.1.2 _ _ _ iv ju
    exact st
  intro i d p q id' hp pq
  obtain_dep ⟨_,_,pp⟩ := (((hit _ _).mp id').2 _).mp hp
  obtain_dep ⟨_,hq,_,_,_,_,_,px,qy,_⟩ := (rule _ _).mp pq
  obtain rfl := (kpair_injective_l M pp px).1
  exact (indexed_point hit id' qy).mpr hq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
