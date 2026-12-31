import Formalizations.UniversalNull.StateSummand
import Formalizations.UniversalNull.AssembleRates

/-! At a limit every summand is interpreted over the same lower generic. The ground dense union remains dense on surviving points. Choose one name for the common extension. -/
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
variable (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (sec : Section_d pairs U T D V g L) (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
variable (ph : Projection_d pairs X R U T h)
variable (ox : Cond_order_d M X R X)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate StateSystem_d / stateSystem_m (w U T c X R h F) in M using I₀ :=
  ⟪(∃ I v, entry_sat_l(I,v,F)) ∧
    (∀ I v, entry_sat_l(I,v,F) → stateSummand_sat_l(w,U,T,X,R,h,I,v)) ∧
    (∀ I v J t, entry_sat_l(I,v,F) → entry_sat_l(J,t,F) →
      ∃ K u L A, entry_sat_l(K,u,F) ∧ composite_sat_l(L,K,I) ∧ composite_sat_l(A,K,J) ∧
        namedAgreement_sat_l(U,T,c,v,L,u) ∧ namedAgreement_sat_l(U,T,c,t,A,u)) ∧
    ∀ y ∈ X, ∃ x ∈ X, ∃ I v p, entry_sat_l(I,v,F) ∧ entry_sat_l(p,x,I) ∧ entry_sat_l(x,y,R)⟫

include hw ou hc high ph ox in
theoremₛ price_limit_family (sys : StateSystem_d pairs w U T c X R h F) :
    CanPriceFamily Z ou w c X R h F := by
  obtain_dep ⟨ne,src,dir,cover⟩ := sys
  obtainₛ E,cut := ⟪x ∈ X | ∃ I v p, entry_sat_l(I,v,F) ∧ entry_sat_l(p,x,I)⟫
  have dense : DenseLabels_d M X R E := by
    intro y hy
    obtain_dep ⟨x,hx,I,v,p,iv,px,xy⟩ := cover _ hy
    exact ⟨x,hx,(cut _).mpr ⟨hx,I,v,p,iv,px⟩,xy⟩
  intro Ξ gg e chk inj full Q dst G read
  have ez := preserves_zfc_l ou Z gg
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  obtain_dep ⟨V',res,ord⟩ := mask_suborder Z ez e inj full ox dst
  have oq := mask_order Z ez e inj full res
  have val I v (iv : ent I v F) := name_value_l (R := T) (z := U) (U := Ξ)
    (summand_name Z (src _ _ iv))
  have inh : ∃ i H, Entry_d (extension_l M zf U T U Ξ) i H G := by
    obtain_dep ⟨I,v,iv⟩ := ne
    obtain_dep ⟨H,vh⟩ := val _ _ iv
    exact ⟨e I,H,(read _ _).mpr ⟨I,v,iv,rfl,vh⟩⟩
  obtain_dep ⟨K,rate,ok⟩ := assemble_rates ez hn ord inh (by
    intro i H ih
    obtain_dep ⟨I,v,iv,rfl,vh⟩ := (read _ _).mp ih
    exact (summand_rates Z hw ou hc high ph gg e chk inj full dst oq (src _ _ iv) vh).1)
    (by
      intro i H j A ih ja
      obtain_dep ⟨I,v,iv,rfl,vh⟩ := (read _ _).mp ih
      obtain_dep ⟨J,t,jt,rfl,ta⟩ := (read _ _).mp ja
      obtain_dep ⟨B,u,L,N,bu,lb,nb,vl,tn⟩ := dir _ _ _ _ iv jt
      obtain_dep ⟨W,uw⟩ := val _ _ bu
      exact ⟨e B,W,(read _ _).mpr ⟨B,u,bu,rfl,uw⟩,
        summand_follows Z ou hc high gg e chk inj full lb vl vh uw,
        summand_follows Z ou hc high gg e chk inj full nb tn ta uw⟩)
    (by
      intro y hy
      obtain_dep ⟨a,ha,aa,rfl⟩ := (dst _).mp hy
      obtain_dep ⟨x,hx,xe,xa,ax⟩ := live_dense Z ox ph gg E dense _ ha aa
      obtain_dep ⟨_,I,v,p,iv,px⟩ := (cut _).mp xe
      obtain_dep ⟨H,vh⟩ := val _ _ iv
      obtain_dep ⟨r,pr⟩ :=
        (summand_rates Z hw ou hc high ph gg e chk inj full dst oq (src _ _ iv) vh).2 _ ax _ px
      exact ⟨e I,H,e p,e x,r,(read _ _).mpr ⟨I,v,iv,rfl,vh⟩,
        (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp px,pr,
        (oq _ _ ((dst _).mpr ⟨x,hx,ax,rfl⟩) hy).mpr xa⟩)
  exact ⟨K,⟨V',res,ord,rate⟩,ok⟩

include hw ou hc high ph ox in
theoremₛ state_limit (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sys : StateSystem_d pairs w U T c X R h F) :
    ∃ u, NamedRate_d M w U T c X R h u ∧
      ∀ I v, ent I v F → NamedAgreement_d M U T c v I u :=
  choose_family Z ou ph hc high enum onto (fun _ _ iv => summand_name Z (sys.2.1 _ _ iv))
    (price_limit_family Z hw ou hc high ph ox sys)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
