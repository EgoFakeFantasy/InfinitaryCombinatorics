import Formalizations.UniversalNull.RowCriterion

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
open Forest Insertion
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
variable (oa : Cond_order_d M A R A) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs A R D V f) {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    (map : Dmap_d C S C A R A h)
local_alias "accept" => Accepted M f Ω
variable (od : Cond_order_d M D V D) (ou : Cond_order_d M U T U)
    (low : Dmap_d U T U D V D k)
    {Γ : M.Domain → Prop} (gg : Generic_d M U T U Γ)
    (push : ∀ i, Ω i ↔ M.mem i D ∧ ∃ u j, Γ u ∧ ent u j k ∧ ent j i V)
variable (rows : ∀ u x, ent u x H ↔
      ∃ i a j, ent u i k ∧ ent x a h ∧ ent a j f ∧ ent j i V)

include Z map low in
theoremₛ projection_rows :
    ∃ H, ∀ u x, ent u x H ↔ ∃ i a j, ent u i k ∧ ent x a h ∧ ent a j f ∧ ent j i V := by
  obtainₛ B,cut := ⟪U ∪ C⟫
  obtainₛ H,graph,read := ⟪u,x ∈ B | ∃ i a j, entry_sat_l(u,i,k) ∧ entry_sat_l(x,a,h) ∧
    entry_sat_l(a,j,f) ∧ entry_sat_l(j,i,V)⟫ using pairs
  refine ⟨H,fun u x => (read _ _).trans ⟨fun r => r.2.2,?_⟩⟩
  rintro ⟨i,a,j,ui,xa,aj,ji⟩
  exact ⟨(cut _).mpr (Or.inl (low.domain _ _ ui).1.1),
    (cut _).mpr (Or.inr (map.domain _ _ xa).1.1),i,a,j,ui,xa,aj,ji⟩

include pr map low rows in
theoremₛ row_values (ui : ent u i k) (xa : ent x a h) (aj : ent a j f) :
    ent u x H ↔ ent j i V := by
  refine (rows _ _).trans ⟨?_,fun ji => ⟨i,a,j,ui,xa,aj,ji⟩⟩
  rintro ⟨i',a',j',ui',xa',aj',ji⟩
  obtain rfl := low.functional _ _ _ ui ui'
  obtain rfl := map.functional _ _ _ xa xa'
  exact pr.1.1.2 _ _ _ aj' aj ▸ ji

include Z oa pr map od low rows in
theoremₛ projection_tests : TestsRows M D V f S h k H := by
  intro u x i a j ui xa aj
  constructor
  · rintro ⟨y,yx,uy⟩
    obtain_dep ⟨r,b,m,ur,yb,bm,mr⟩ := (rows _ _).mp uy
    obtain rfl := low.functional _ _ _ ui ur
    have hm := pr.1.output_mem_of_pairMember bm
    exact ⟨m,⟨hm,proper Z hm,mr⟩,pr.2.2.1 _ _ _ _ bm aj (map.mono _ _ _ _ yb xa yx)⟩
  rintro ⟨m,mi,mj⟩
  obtain_dep ⟨b,ba,bm⟩ := lift_below Z pr aj (show Below_d M D V D m j from ⟨mi.1,mi.2.1,mj⟩)
  obtain_dep ⟨y,v,yx,yv,vb⟩ := map.lower_l oa xa ba
  obtain_dep ⟨l,lm,vl⟩ := lower_below Z pr bm vb
  exact ⟨y,yx.2.2,(rows _ _).mpr ⟨i,v,l,ui,yv,vl,
    od.trans _ _ _ lm.1 mi.1 (low.domain _ _ ui).2.1 lm.2.2 mi.2.2⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
