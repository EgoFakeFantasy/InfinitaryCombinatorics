import Formalizations.UniversalNull.LimitRatesFrom
import Formalizations.UniversalNull.ChooseFamily

/-! Each summand of a limit consists of an early section and a rate name mapped along the corresponding lower section. -/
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
    (pa : Projection_d pairs X R C S a) (up : Section_d pairs X R C S a I)
    (square : ∀ p x i j, ent p x I → ent p i f → ent x j h → ent i j L)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)
local_alias "slice" => projected M D V g Ξ
local_alias "atU" => extension_l M zf U T U Ξ
local_alias "zu" => preserves_zfc_l ou Z gg
variable (e : M.Domain → (atU).Domain)
    (chk : ∀ x s, Check_d M c x s → Qval_d M U T U Ξ s (e x))
    (inj : Function.Injective e)
    (full : ∀ x v, (atU).mem v (e x) ↔ ∃ p, M.mem p x ∧ e p = v)
    {Q' R' : (atU).Domain}
    (dst : ∀ y, (atU).mem y Q' ↔ ∃ x, M.mem x X ∧ Accepted M h Ξ x ∧ e x = y)
    (oq : ∀ x y, (atU).mem (e x) Q' → (atU).mem (e y) Q' →
      (Entry_d (atU) (e x) (e y) R' ↔ ent x y R))
local_alias "ut" => interp zu
local_alias "edgeU" => Entry_d (atU)
variable (ox : Cond_order_d M X R X)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate LimitFace_d / limitFace_m (D V b C S f U T X R h L I) in M using I₀ :=
  ⟪cond_order_sat_l(D,V,D) ∧ cond_order_sat_l(C,S,C) ∧ Insertion.projection_sat_l(C,S,D,V,f) ∧
    b ∈ D ∧ (∀ p ∈ D, entry_sat_l(p,b,V)) ∧
    (∃ g, Insertion.projection_sat_l(U,T,D,V,g) ∧ section_sat_l(U,T,D,V,g,L)) ∧
    (∃ a, Insertion.projection_sat_l(X,R,C,S,a) ∧ section_sat_l(X,R,C,S,a,I)) ∧
    ∀ p x i j, entry_sat_l(p,x,I) → entry_sat_l(p,i,f) → entry_sat_l(x,j,h) → entry_sat_l(i,j,L)⟫

set_predicate StateSummand_d / stateSummand_m (w U T X R h I v) in M using I₀ :=
  ⟪∃ D V b C S f L t, LimitFace_d(D,V,b,C,S,f,U,T,X,R,h,L,I) ∧
    namedRate_sat_l(w,D,V,b,C,S,f,t) ∧ nmap_sat_l(L,t,v)⟫
end

theoremₛ summand_name (src : StateSummand_d pairs w U T X R h I v) : Name_d M U v := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,_,⟨_,_,s⟩,_⟩,_,tv⟩ := src
  exact nmap_name_l M zf (fun _ _ r => s.1.output_mem_of_pairMember r) tv

include hw ou hc high ph gg chk inj full dst oq in
theoremₛ summand_rates (src : StateSummand_d pairs w U T X R h I v)
    {H' : (atU).Domain} (vh : Qval_d M U T U Ξ v H') :
    RatesFrom_d ut (e w) Q' R' (e I) H' ∧
      ∀ x, Accepted M h Ξ x → ∀ p, ent p x I → ∃ r, edgeU (e p) r H' := by
  obtain_dep ⟨D,V,b,C,S,f,L,t,⟨d,c,p,m,hi,⟨g,r,s⟩,⟨a,z,y⟩,sq⟩,nt,tv⟩ := src
  exact limit_rates_from Z hw d c p m hi ou r s hc high ph z y sq gg e chk inj full dst oq nt tv vh

include ou hc high gg chk inj full in
theoremₛ summand_follows (comp : Composite_d M J K I)
    (ag : NamedAgreement_d M U T c v J u)
    {H' A' : (atU).Domain} (vh : Qval_d M U T U Ξ v H') (va : Qval_d M U T U Ξ u A') :
    SheetExtends_d (atU) (e I) H' (e K) A' := by
  have map := transfer_composite Z zu e inj full comp
  have follow := read_agreement Z ou hc high ag _ gg e chk inj full _ _ vh va
  intro p x r px pr
  obtain_dep ⟨q,pq,qx⟩ := (map _ _).mp px
  obtain_dep ⟨s,qs,rs⟩ := follow _ _ _ pq pr
  exact ⟨q,s,qx,qs,rs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
