import Formalizations.UniversalNull.ChooseRating

/-! Evaluate an arbitrary ground relation of labels and names with a single name, allowing repeated labels. -/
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
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)

variable (M : Structure.{u}) in
set_predicate LabelPair_d / labelPair_m (D b p q) in M :=
  ⟪∃ I t s, kpair_sat_l(p,I,t) ∧ check_sat_l(b,I,s) ∧ nkpair_sat_l(D,s,t,q)⟫

include Z hb in
theoremₛ labelled_names (nt : ∀ I t, ent I t F → Name_d M D t) :
    ∃ N, (∀ q, M.mem q N ↔ ∃ I t s, ent I t F ∧ Check_d M b I s ∧ Nkpair_d M D s t q) ∧
      ∀ q, M.mem q N → Name_d M D q := by
  obtainₛ P,cut := ⟪p ∈ F | ∃ I t, kpair_sat_l(p,I,t)⟫
  obtainₛ N,get := ⟪p ∈ P ↦ q | labelPair_sat_l(D,b,p,q)⟫
  case total =>
    intro p hp
    obtain_dep ⟨_,I,t,key⟩ := (cut _).mp hp
    obtain_dep ⟨s,cs,_,_⟩ := zf_check_l M zf hb I
    obtain_dep ⟨q,qt⟩ := nkpair_l M zf D s t
    exact ⟨q,I,t,s,key,cs,qt⟩
  case unique =>
    rintro p _ q r ⟨I,t,s,key,cs,qt⟩ ⟨J,u,a,key',ca,ru⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    obtain rfl := check_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ cs ca
    exact nkpair_unique_l M Z.1 qt ru
  have law q : M.mem q N ↔ ∃ I t s, ent I t F ∧ Check_d M b I s ∧ Nkpair_d M D s t q := by
    refine (get q).trans ⟨?_,?_⟩
    · rintro ⟨p,hp,I,t,s,key,cs,qt⟩
      exact ⟨I,t,s,⟨p,key,((cut _).mp hp).1⟩,cs,qt⟩
    rintro ⟨I,t,s,⟨p,key,pf⟩,cs,qt⟩
    exact ⟨p,(cut _).mpr ⟨pf,I,t,key⟩,I,t,s,key,cs,qt⟩
  refine ⟨N,law,?_⟩
  intro q hq
  obtain_dep ⟨I,t,s,it,cs,qt⟩ := (law _).mp hq
  obtain_dep ⟨s',cs',name,_⟩ := zf_check_l M zf hb I
  obtain rfl := check_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ cs cs'
  exact nkpair_name_l M zf name (nt _ _ it) qt

include Z od hb in
theoremₛ relation_name (nt : ∀ I t, ent I t F → Name_d M D t) :
    ∃ t, Name_d M D t ∧ ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (atD Ω).Domain,
      chkD Ω e → ∀ G, valD Ω t G → ∀ i H,
        Entry_d (atD Ω) i H G ↔ ∃ I v, ent I v F ∧ e I = i ∧ valD Ω v H := by
  obtain_dep ⟨N,law,names⟩ := labelled_names Z hb nt
  obtain_dep ⟨t,name⟩ := ng_name_exists_l M zf D N
  refine ⟨t,name.1,?_⟩
  intro Ω gs e chk G vg i H
  constructor
  · rintro ⟨u,key,ug⟩
    obtain_dep ⟨q,hq,vq⟩ := (ng_value_l od zf gs name vg _).mp ug
    obtain_dep ⟨I,v,s,iv,cs,qv⟩ := (law _).mp hq
    obtain_dep ⟨K,vk⟩ := name_value_l (R := V) (z := D) (U := Ω) (nt _ _ iv)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ key (nkpair_val_l od zf gs qv (chk _ _ cs) vk vq)
    exact ⟨I,v,iv,rfl,vk⟩
  rintro ⟨I,v,iv,rfl,vh⟩
  obtain_dep ⟨s,cs,_,_⟩ := zf_check_l M zf hb I
  obtain_dep ⟨q,qv⟩ := nkpair_l M zf D s v
  have hq := (law _).mpr ⟨I,v,s,iv,cs,qv⟩
  obtain_dep ⟨u,vu⟩ := name_value_l (R := V) (z := D) (U := Ω) (names _ hq)
  exact ⟨u,nkpair_val_l od zf gs qv (chk _ _ cs) vh vu,
    (ng_value_l od zf gs name vg _).mpr ⟨q,hq,vu⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
