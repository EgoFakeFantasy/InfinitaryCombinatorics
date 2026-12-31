import Formalizations.UniversalNull.ConditionalChoice
import Formalizations.UniversalNull.RateAgreement
import Formalizations.UniversalNull.ForceChargeHit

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
open Samples.Disintegration Samples.Average Birth Samples.Mesh
variable {Γ H' A' B' U' T' K' : M.Domain}
variable (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y W y, ent Y y L → ent W y L → Y = W)
    (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (ch : Charge_d pairs w A R o f)
    (margin : ∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (exhaust : Exhaust_d pairs w B S z L H F)
    (live : ∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y)
    (source : ∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (good : ∀ j, M.mem j J → ∀ x, Samples.Vote_d M F x j → ChargeHit_d M f x)
    (factors : ∀ x r, M.mem x A → Factor_d pairs w B z L A R f x r → Balanced_d pairs w B z L H F x r)
variable (nt : NamedCharge_d M w D V b A R o t)
    (view : FilteredView Z od b w B L A R o J F H t)

include od hb top reg alg big emb mono tr hw onto factors nt view in
theoremₛ factor_agreement (hc : Check_d M b C c)
    (specified : ∀ i x r, ent i x k → ent i r C →
      M.mem x A ∧ Factor_d pairs w B z L A R f x r) :
    NamedAgreement_d M D V b c k t := by
  apply force_agreement Z od hb top enum onto (check_name_l M (check_range_l M zf) hb hc) nt.1
  intro Ω gs e chk inj full T U vt vu
  obtain rfl := qval_unique_l vt (chk _ _ hc)
  obtain_dep ⟨Γ,trace,uval⟩ := view _ gs e chk inj full _ vu
  have ez := ezD gs
  intro i' x' r' ix' ir'
  obtain_dep ⟨i,x,ix,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full ix'
  obtain_dep ⟨j,r,jr,eq,rfl⟩ := image_entry_pull_l kp ez.1 e inj full ir'
  obtain rfl := inj eq
  obtain ⟨hx,fact⟩ := specified _ _ _ ix jr
  obtain_dep ⟨_,_,ff⟩ := uval.1.1
  obtain_dep ⟨s,_,xs⟩ := ff.2.2 _ ((image_member_l e inj full).mpr hx)
  exact ⟨s,xs,read_balanced Z hw od gs reg alg big emb mono tr ez e inj full trace uval
    (factors _ _ hx fact) xs⟩

include hw od hb top reg alg big emb mono pan tr ultra exhaust source good ch nt view onto in
theoremₛ conditional_support (hx : M.mem x A) (yy : ent Y y L)
    (m : BooleanZF.Meet_d pairs A R x y a) :
    ChargeHit_d M f a ↔ ∃ p, M.mem p Y ∧ ChargeAt_d M D V b t x p := by
  have yb := emb.function.input_mem_of_pairMember yy
  constructor
  · intro pos
    have ny : Y ≠ z := by
      intro eq
      obtain_dep ⟨r,ar,n,k,nk,i,ik⟩ := pos
      have yz := emb.function.1.2 _ _ _ (eq ▸ yy) emb.zero
      have az := big.order.antisymm _ _ m.1 big.bot_mem
        (yz ▸ (BooleanZF.meet_bounds_d pairs big.order m).2) (big.bot_le _ m.1)
      exact (ch.2.1 _ _ ar).2.1 az _ _ nk _ ik
    obtain_dep ⟨l,hl,heavy⟩ := source _ pos
    obtain_dep ⟨X,xb,nz,xy,n,hn,stable⟩ :=
      lower_of_frequency Z hw alg big emb pan tr ultra exhaust hx yy ny m hl heavy
    obtain_dep ⟨p,px⟩ := nonempty_open Z reg nz
    have hp := (((reg.1 _).mp xb).1 _ px).1
    refine ⟨p,((reg.2.2 _ _).mp xy).2.2 _ px,(must_hit Z od hb top enum onto nt.1 hp).mpr ?_⟩
    intro Ω gs gp e chk inj full v vt
    obtain_dep ⟨Γ,trace,uval⟩ := view _ gs e chk inj full _ vt
    exact read_stable Z hw od gs reg alg big emb mono (ezD gs) e inj full trace uval hx xb ⟨p,gp,px⟩ hn stable
  rintro ⟨p,py',yes⟩
  have hp := (((reg.1 _).mp yb).1 _ py').1
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l od enum onto hp (proper Z hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  obtain_dep ⟨v,vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  obtain_dep ⟨Γ,trace,uval⟩ := view _ gs e chk inj full _ vt
  exact read_hit Z od gs reg alg big emb mono pan tr (ezD gs) e inj full trace uval good hx yy
    ⟨p,gp,py'⟩ m ((charge_hit_truth Z od gs hb e chk x vt).mp ⟨p,gp,yes⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
