import Formalizations.UniversalNull.UniformSeen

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
variable (ord : Cond_order_d M e J e) (names : FactorNames_d M e J A T t)
    (step : Two_step_d M e J e d A T N C K) (dst : Cond_order_d M C K C)
    (ro : Regular_d M C K D V z)
    (eval : Evaluates_d M w P e J d A C D L Λ) (hk : M.mem k w)
variable (mark : MarkRelation_d M v O b k P s B W e J μ)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate BirthTable_d / birthTable_m (w P s R v O b B W e J d A L C H) in M using I₀ :=
  ⟪∀ q y, entry_sat_l(q,y,H) ↔ q ∈ s ∧ y ∈ C ∧ ∃ p h U u,
    kpair_sat_l(y,p,h) ∧ CantorMass.clopen_sat_l(w,P,U) ∧ check_sat_l(d,U,u) ∧
    RandomInput.rect_sat_l(e,J,A,L,u,p,h) ∧ carriesLabel_sat_l(w,P,s,R,v,O,b,B,W,e,J,p,U,q)⟫

theoremₛ birth_table (w P s R v O b B W e J d A L C : M.Domain) :
    ∃ H, BirthTable_d pairs w P s R v O b B W e J d A L C H := by
  obtainₛ X,un := ⟪s ∪ C⟫
  obtainₛ H,_gr,law := ⟪q,y ∈ X | q ∈ s ∧ y ∈ C ∧ ∃ p h U u,
    kpair_sat_l(y,p,h) ∧ CantorMass.clopen_sat_l(w,P,U) ∧ check_sat_l(d,U,u) ∧
    RandomInput.rect_sat_l(e,J,A,L,u,p,h) ∧ carriesLabel_sat_l(w,P,s,R,v,O,b,B,W,e,J,p,U,q)⟫ using pairs
  exact ⟨H,fun q y => (law _ _).trans ⟨fun h => h.2.2,
    fun h => ⟨(un _).mpr (.inl h.1),(un _).mpr (.inr h.2.1),h⟩⟩⟩

variable (table : BirthTable_d pairs w P s R v O b B W e J d A L C H)
    (column : ∀ r X, ent r X Φ → ∀ x, M.mem x X → ∀ p h, KPair_d M x p h → Cmp_d M e J e p r)

include hw py ord names step dst ro eval hk mark table column in
theoremₛ birth_events (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ Ψ, fn Ψ s D ∧ (∀ q Y, ent q Y Ψ ↔ M.mem q s ∧ EventClosure_d M C K H q Y) ∧
      SampleSupport_d pairs w P μ s R e J k D V z Φ Ψ Λ := by
  obtain_dep ⟨Ψ,ff,read⟩ := occurrence_map Z dst ro s H
  obtain_dep ⟨ν,lab⟩ := settled_labels Z v O b B W e J k P s
  refine ⟨Ψ,ff,read,unsettled_support Z ord mark lab
    (birth_support Z ord names step dst ro eval enum onto column (fun _ _ h => ((read _ _).mp h).2) ?_)⟩
  intro q hq y hy qy
  obtain_dep ⟨_,_,p,h,U,u,ps,cu,check,rect,hp,k',hk',a,ha,aq,all⟩ := (table _ _).mp qy
  refine ⟨p,h,U,u,ps,cu,check,rect,?_⟩
  intro j hj t ht tj
  obtain_dep ⟨x,hx,xj,settled⟩ := all _ hj
  obtain ⟨rfl,rfl⟩ := Prefix.unary_decode Z hw py hk hk' ht hx tj xj
  refine ⟨a,ha,aq,?_⟩
  intro r hr rp
  exact (lab _ ht _ ha _ hr).mpr (fun c hc cr => settled _ hc (ord.trans _ _ _ hc hr hp cr rp))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
