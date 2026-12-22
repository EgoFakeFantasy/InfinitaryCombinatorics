import Formalizations.UniversalNull.FibreExtension
import Formalizations.UniversalNull.RandomFibreGraph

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

def SplitName (Ω : M.Domain → Prop) (X F s : M.Domain) (v : (atD Ω).Domain) : Prop :=
  ∃ t u, Nmap_d M F s t ∧ Curry_d M D X t u ∧ Qval_d M D V D Ω u v

include Z step in
theoremₛ split_code (F s : M.Domain) :
    ∃ v, (∃ u, Nmap_d M F s u ∧ Curry_d M D X u v) ∧ Name_d M D v := by
  obtain_dep ⟨u,m⟩ := nmap_exists_l M zf F s
  obtain_dep ⟨v,c,n,_⟩ := two_step_curry_l M zf step u
  exact ⟨v,⟨u,m,c⟩,n⟩

include Z in
theoremₛ split_code_unique (first : ∃ u, Nmap_d M F s u ∧ Curry_d M D X u v)
    (second : ∃ u, Nmap_d M F s u ∧ Curry_d M D X u t) : v = t := by
  obtain_dep ⟨u,m,c⟩ := first
  obtain_dep ⟨u',m',c'⟩ := second
  obtain rfl := nmap_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ m m'
  exact curry_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ _ c c'

theoremₛ split_unique {v t : (atD Ω).Domain} (first : SplitName Z (V := V) Ω X F s v)
    (second : SplitName Z (V := V) Ω X F s t) : v = t := by
  obtain_dep ⟨u,a,m,c,av⟩ := first
  obtain_dep ⟨j,d,n,k,dt⟩ := second
  obtain rfl := split_code_unique Z (F := F) (X := X) ⟨u,m,c⟩ ⟨j,n,k⟩
  exact qval_unique_l av dt

include step in
theoremₛ split_pool (F E : M.Domain) :
    ∃ H G, fn H E G ∧ (∀ s v, ent s v H ↔ M.mem s E ∧ ∃ u, Nmap_d M F s u ∧ Curry_d M D X u v) ∧
      ∀ v, M.mem v G → Name_d M D v := by
  obtainₛ G,dom,H,fh,col := ⟪s ∈ E ↦ v | ∃ u, nmap_sat_l(F,s,u) ∧ curry_sat_l(D,X,u,v)⟫ using pairs
  case total =>
    intro s _
    obtain_dep ⟨v,rel,_⟩ := split_code Z step F s
    exact ⟨v,rel⟩
  case unique => exact fun _ _ _ _ => split_code_unique Z
  refine ⟨H,G,fh,col,?_⟩
  intro v hv
  obtain_dep ⟨s,_,u,_,c⟩ := (dom _).mp hv
  obtain_dep ⟨t,d,n,eq⟩ := two_step_curry_l M zf step u
  exact (eq _ c).symm ▸ n


include step in
theoremₛ split_total (Ω : M.Domain → Prop) (F s : M.Domain) :
    ∃ v, SplitName Z (D := D) (V := V) Ω X F s v := by
  obtain_dep ⟨a,⟨u,m,c⟩,n⟩ := split_code Z step F s
  obtain_dep ⟨v,vn⟩ := name_value_l (R := V) (z := D) (U := Ω) n
  exact ⟨v,u,a,m,c,vn⟩

include od gen step map in
theoremₛ split_name (va : Qval_d M D V D Ω A P')
    {v : (atD Ω).Domain} (sp : SplitName Z Ω X F s v) :
    Name_d (atD Ω) P' v := by
  obtain_dep ⟨u,a,m,c,vn⟩ := sp
  have nu := nmap_name_l M zf (fun _ _ h => (map.domain _ _ h).2.1) m
  exact curry_second_name_l od zf gen step nu c va vn

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
