import Formalizations.UniversalNull.RelativeNames
import Formalizations.UniversalNull.RandomProjection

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
variable (ord : Cond_order_d M v L v) (hd : M.mem d v)
    (os : Cond_order_d M s R s) (hb : M.mem b s) (high : ∀ p, M.mem p s → ent p b R)
    (covers : ∀ r, M.mem r v → ∃ q, ent b q G ∧ ent r q L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

variable (nt : Name_d M v T) (na : Name_d M v A) (nh : Name_d M v t)
    (values : ForestValues Z w s G R b v L d A T t ord)

include ord hd nt na nh values in
theoremₛ relative_forces (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Forces_d M v L v (preord_m .newest (.bound 1)) (ord_env_l M A T) d ∧
      Forces_d M v L v (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) d := by
  constructor
  · apply forces_countable_l ord zf enum onto _ (preord_m_freeClosed _ _ rfl rfl) _
      (Fin.cases na (Fin.cases nt (fun i => i.elim0))) hd (proper Z hd)
    intro Γ bg gd η vals
    obtain_dep ⟨ι,chk,_⟩ := check_map_l ord zf bg gd
    obtain_dep ⟨h,vh⟩ := name_value_l (R := L) (z := v) (U := Γ) nh
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,oc,_⟩ :=
      values Γ bg gd ι chk _ _ _ (vals 0) (vals 1) vh
    exact (preord_sat_l (preserves_zfc_l ord Z bg).1 η .newest (.bound 1)).mpr ⟨oc.refl,oc.trans⟩
  apply forces_countable_l ord zf enum onto _ (top_m_freeClosed _ _ _ rfl rfl rfl) _
    (Fin.cases nh (Fin.cases na (Fin.cases nt (fun i => i.elim0)))) hd (proper Z hd)
  intro Γ bg gd η vals
  obtain_dep ⟨ι,chk,_⟩ := check_map_l ord zf bg gd
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,top⟩ :=
    values Γ bg gd ι chk _ _ _ (vals 1) (vals 2) (vals 0)
  exact (top_sat_l (preserves_zfc_l ord Z bg).1 η (.bound 1) (.bound 2) .newest).mpr top

include hw ord hd os hb high covers in
theoremₛ relative_step (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fg : fn G s v) (top : ∀ q, M.mem q v → ent q d L) :
    ∃ A T t U C K x f, Name_d M v A ∧ Name_d M v T ∧ Name_d M v t ∧
      ForestValues Z w s G R b v L d A T t ord ∧
      Forces_d M v L v (preord_m .newest (.bound 1)) (ord_env_l M A T) d ∧
      Two_step_d M v L v d A T U C K ∧ Cond_order_d M C K C ∧ Name_pool_d M v A t U ∧
      KPair_d M x d t ∧ M.mem x C ∧ (∀ y, M.mem y C → ent y x K) ∧
      Projection_d pairs C K v L f ∧ ∀ y p, ent y p f ↔ M.mem y C ∧ ∃ r, KPair_d M y p r := by
  obtain_dep ⟨A,T,t,na,nt,nh,vals⟩ := relative_names Z hw ord hd os hb high covers fg
  obtain ⟨pre,ft⟩ := relative_forces Z ord hd nt na nh vals enum onto
  obtain_dep ⟨U,C,K,step,dst,pool,x,xt,hx,mx⟩ :=
    two_step_pointed_l ord zf na nt nh hd (proper Z hd) pre ft
  obtain_dep ⟨f,pr,read⟩ := project_step Z ord top step nt dst xt hx
  exact ⟨A,T,t,U,C,K,x,f,na,nt,nh,vals,pre,step,dst,pool,xt,hx,mx,pr,read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
