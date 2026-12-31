import Formalizations.UniversalNull.FastStage
import Formalizations.UniversalNull.Endgame
import Formalizations.UniversalNull.PreparationFamily

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
variable {M : Structure.{1}} (Z : M.Models ZFC)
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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate FastMarks_d / fastMarks_m (w k D R S) in M using I₀ :=
  ⟪∀ K, K ⊆ D → Formula.satisfies_cardinalLessOrEqual_iff(K,k) →
    ∀ d ∈ D, ∃ e C, e ∈ D ∧ entry_sat_l(e,d,S) ∧ total_sat_l(w,e,R,C) ∧
      ∀ u ∈ K, ∀ f ∈ D, entry_sat_l(f,e,S) → entry_sat_l(f,u,S) → fast_sat_l(w,f,e,u,R,C)⟫

include prep gen gb chk full inj in
theoremₛ below_dominating (inf : M.IsInfiniteCardinal pairs w k)
    (cc : Ccc_d M pairs k B R B) (marks : FastMarks_d pairs w k D R S) :
    BelowDom_d (pairing ez) (ι w) (ι k) := by
  intro X size family
  obtainₛ W,pr := ⟪w × w⟫ using pairs
  have sm := ZF.infinite_product_l pairs zf prep.omega prep.inf prep.inf.2 prep.inf.2 pr
  obtain_dep ⟨K,kd,small,read⟩ := cover_family Z prep gen gb ι chk full inj inf cc sm size
  obtain_dep ⟨e,C,p,he,hp,gp,tot,speed⟩ := find_mark Z prep gen gb (marks K kd small)
  obtain_dep ⟨g,fg,law⟩ := read_function Z prep gen gb ι chk full inj he ⟨p,hp,gp⟩ tot
  refine ⟨g,fg,?_⟩
  rintro y hy ⟨l',hl',le⟩
  obtain_dep ⟨l,hl,rfl⟩ := (full w l').mp hl'
  obtain_dep ⟨d,hk,⟨q,hq,gq⟩,H,rows⟩ := read y hy
  have hd := kd d hk
  have actual n i (hn : M.mem n w) (hi : M.mem i w) :
      Entry_d (target) (ι n) (ι i) y ↔ ∃ t, (M.mem t d ∧ Ω t) ∧ Answer_d M H n i t := by
    obtain_dep ⟨x,pair⟩ := (pairs).total n i
    have hw := (pr x).mpr ⟨n,hn,i,hi,pair⟩
    constructor
    · rintro ⟨v,eq,vy⟩
      have same := kpair_unique_l (target) (ez).1 eq (image_kpair_l ι full pair)
      obtain_dep ⟨t,gt,xt⟩ := (rows x hw).mp (same ▸ vy)
      exact ⟨t,gt,x,pair,xt⟩
    rintro ⟨t,gt,u,pu,ut⟩
    exact ⟨ι x,image_kpair_l ι full pair,(rows x hw).mpr ⟨t,gt,(pairs).unique pu pair ▸ ut⟩⟩
  obtain_dep ⟨r,gr,n,hn,nl,j,hj,i,hi,ij,⟨u,ue,ru,ju⟩,v,vd,rv,iv⟩ :=
    generic_overtake Z prep gen he hp gp hd hq gq (speed d hk) (H := H) (by
      intro n hn
      obtain_dep ⟨x,hx,nx⟩ := (family y hy).2.2 (ι n) ((image_member_l ι inj full).mpr hn)
      obtain_dep ⟨i,hi,rfl⟩ := (full w x).mp hx
      exact ⟨i,hi,(actual n i hn hi).mp nx⟩) hl
  have gu := gen.upward r u gr (prep.sys.inside e he u ue).1 ru
  have gv := gen.upward r v gr (prep.sys.inside d hd v vd).1 rv
  exact le (ι n) ((image_member_l ι inj full).mpr hn)
    (fun h => nl ((image_member_l ι inj full).mp h))
    (ι j) ((image_member_l ι inj full).mpr hj) (ι i) ((image_member_l ι inj full).mpr hi)
    ((image_member_l ι inj full).mpr ij)
    ⟨(law n j hn hj).mpr ⟨u,⟨ue,gu⟩,ju⟩,(actual n i hn hi).mpr ⟨v,⟨vd,gv⟩,iv⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
