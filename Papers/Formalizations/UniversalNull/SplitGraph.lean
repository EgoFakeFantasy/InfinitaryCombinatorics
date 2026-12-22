import Formalizations.UniversalNull.SplitNames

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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
variable (e : M.Domain → (atD Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x))
    (inj : Function.Injective e)
    (full : ∀ q v, (atD Ω).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' S' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y)
    (op : ∀ p q, (atD Ω).mem (e p) P' → (atD Ω).mem (e q) P' →
        (Entry_d (atD Ω) (e p) (e q) S' ↔ ent p q S))
    (small : Cond_order_d (atD Ω) P' S' P')
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "ip" => kpair_interpretation_l (atD Ω) (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
variable (nm : FibreName_d M D b f A) (ct : Check_d M b S T)
    (step : Two_step_d M D V D b A T W X Y) (big : Cond_order_d M X Y X)
    (rule : ∀ p x, ent p x F ↔ M.mem p C ∧
      ∃ i t, ent p i f ∧ Check_d M b p t ∧ KPair_d M x i t)
    (map : Dmap_d C S C X Y X F)

include Z in
theoremₛ evaluation_composite (E H L : M.Domain) :
    ∃ J, ∀ x y, ent x y J ↔ M.mem x E ∧ ∃ v, ent x v H ∧ ent v y L := by
  obtain_dep ⟨R,ran⟩ := check_range_l M zf L
  obtainₛ U,un := ⟪E ∪ R⟫
  obtainₛ J,gj,law := ⟪x,y ∈ U | x ∈ E ∧ ∃ v, entry_sat_l(x,v,H) ∧ entry_sat_l(v,y,L)⟫ using pairs
  refine ⟨J,fun x y => (law _ _).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro ⟨hx,v,xv,vy⟩
  exact ⟨(un _).mpr (.inl hx),(un _).mpr (.inr ((ran _).mpr ⟨_,vy⟩)),hx,v,xv,vy⟩

include od gen chk inj full step in
theoremₛ split_graph (F E : M.Domain) :
    ∃ J, ∀ x y, Entry_d (atD Ω) x y J ↔
      ∃ s, M.mem s E ∧ e s = x ∧ SplitName Z Ω X F s y := by
  obtain_dep ⟨H,G,fh,col,names⟩ := split_pool Z step F E
  obtain_dep ⟨L,_,graph⟩ := ng_graph_l od zf gen step.base names e chk
  obtain_dep ⟨J,law⟩ := evaluation_composite ez (e E) (e H) L
  refine ⟨J,?_⟩
  intro x y
  refine (law _ _).trans ⟨?_,?_⟩
  · rintro ⟨_,v,xv,vy⟩
    obtain_dep ⟨s,u,su,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full xv
    obtain_dep ⟨hs,t,m,c⟩ := (col _ _).mp su
    obtain_dep ⟨a,_,eq,val⟩ := (graph _ _).mp vy
    have au : a = u := inj eq
    subst a
    exact ⟨s,hs,rfl,t,u,m,c,val⟩
  rintro ⟨s,hs,rfl,t,u,m,c,val⟩
  have su := (col _ _).mpr ⟨hs,t,m,c⟩
  have vy := (graph (e u) y).mpr ⟨u,fh.output_mem_of_pairMember su,rfl,val⟩
  exact ⟨(image_member_l e inj full).mpr hs,e u,(image_entry_iff_l e inj full
      (KP.exists_pair kp) ez.1 _ _ _).mp su,vy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
