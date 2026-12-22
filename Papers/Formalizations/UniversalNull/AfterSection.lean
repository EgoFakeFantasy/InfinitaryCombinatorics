import Formalizations.UniversalNull.PointMaps
import Formalizations.UniversalNull.SectionExtension
import YesMetaZFC.Model.Forcing.Stage.NameMap.Composition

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
variable (ou : Cond_order_d M U T U) (pg : Projection_d pairs U T D V g)
    (nt : Name_d M D t) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "liveC" => Accepted M f
local_alias "liveU" => Accepted M g
variable (sec : Section_d pairs U T D V g l) (hd : M.mem d U) (high : ∀ u, M.mem u U → ent u d T)
    (ox : Cond_order_d M X B X) (hc : M.mem c X) (roof : ∀ i, M.mem i X → ent i c B)
    (km : PointMap_d pairs U T X B c k) (comp : Composite_d M l k L)
    {Ξ : M.Domain → Prop} (gg : Generic_d M X B X Ξ)
    (ι : M.Domain → (extension_l M zf X B X Ξ).Domain)
    (ce : ∀ x s, Check_d M c x s → Qval_d M X B X Ξ s (ι x))
local_alias "atU" => extension_l M zf U T U
local_alias "atX" => extension_l M zf X B X Ξ
local_alias "π" => projected M D V g

include od hb top ou pg sec hd high ox hc roof km comp gg ce in
theoremₛ after_section :
    ∃ Γ, Generic_d M U T U Γ ∧ (∀ i, Ξ i ↔ M.mem i X ∧ ∃ u j, Γ u ∧ ent u j k ∧ ent j i B) ∧
      Miso_over_d (atU Γ) atX (Gval_d M U T U Γ) (fun p y => ι p = y) ∧
      ∃ e : M.Domain → (atD (π Γ)).Domain, chkD (π Γ) e ∧ Function.Injective e ∧
        (∀ x v, (atD (π Γ)).mem v (e x) ↔ ∃ y, M.mem y x ∧ e y = v) ∧
      ∃ m : (atD (π Γ)).Domain → (atX).Domain, Function.Injective m ∧
        (∀ x v, (atX).mem v (m x) ↔ ∃ y, (atD (π Γ)).mem y x ∧ m y = v) ∧
        (∀ x, m (e x) = ι x) ∧
        ∀ a s t, valD (π Γ) s a → Nmap_d M L s t → Qval_d M X B X Ξ t (m a) := by
  obtain_dep ⟨i,gi⟩ := gg.inhabited
  have gc := gg.upward _ _ gi hc (roof _ (gg.proper _ gi).1)
  have map := ((point_map_iff Z ox roof).mp km).2
  have reg := map.regular_l ox
  have dense := fun y (h : Below_d M X B X y c) => map.dense y h.1 h.2.1
  have gu := reg_generic_l ou ox zf reg gg (reg.dense_hit_l zf ox gg gc dense)
  obtain_dep ⟨j,values,mem,ji,jo,over⟩ := reg.dense_ground_values_l zf ou ox map.functional gg gc dense
  let Γ := Pull_generic_d M k Ξ
  obtain_dep ⟨u,hu⟩ := gu.inhabited
  have gd := gu.upward _ _ hu hd (high _ (gu.proper _ hu).1)
  obtain_dep ⟨r,cr,_,_⟩ := check_map_l ou zf gu gd
  obtain_dep ⟨e,chk,inj,full,m,mi,mf,same,vals⟩ := section_extension Z od ou pg hb top gu sec gd r cr
  have eq p y := (over p y).trans (gval_check_map_l ox zf gg gc ι ce _ _)
  have push := km.2.push_pull_l zf ox gg gc
  refine ⟨Γ,gu,fun x => Iff.of_eq (congrFun push.symm x),⟨j,mem,ji,jo,eq⟩,
    e,chk,inj,full,(fun x => j (m x)),ji.comp mi,?_,?_,?_⟩
  · intro x y
    obtain_dep ⟨a,rfl⟩ := jo y
    exact (mem _ _).symm.trans ((mf _ _).trans
      (exists_congr fun _ => and_congr Iff.rfl ji.eq_iff.symm))
  · intro x
    change j (m (e x)) = ι x
    rw [same]
    exact ((eq _ _).mp ((gval_check_map_l ou zf gu gd r cr _ _).mpr rfl)).symm
  intro a s t va st
  obtain_dep ⟨y,sy⟩ := nmap_exists_l M zf l s
  obtain_dep ⟨z,yz⟩ := nmap_exists_l M zf k y
  obtain rfl := nmap_unique_l M Z.1 (check_ind_l M zf) L s t z st (nmap_comp_l zf comp sy yz)
  exact values _ _ _ (vals _ _ _ va sy) yz

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
