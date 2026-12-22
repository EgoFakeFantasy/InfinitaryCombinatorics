import Formalizations.UniversalNull.PlanSquare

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
variable (pq : Projection_d pairs P O D V q)
local_alias "liveP" => Accepted M q
variable (view : PlanView Z od w b U T g C S f P O q J t)
    (desc : RowDescent_d M D V b t U C f H)
    {Γ : M.Domain → Prop} (gu : Generic_d M U T U Γ)
    (lower : projected M D V g Γ = Ω)
    (hd : M.mem d U) (high : ∀ u, M.mem u U → ent u d T)


include od oc pr gen hb top ou pg nt enum onto pq view desc gu lower hd high in
theoremₛ plan_column (vx : ent v x J) (vi : ent v i q) (xi : ent x i f) :
    SurvivesRows M C S H Γ x ↔ Ω i := by
  obtain ⟨lift,ok⟩ := plan_trace Z od pr hb top ou pg nt enum onto pq view H desc
  refine ⟨fun sx => (live_at Z pr xi).mp
    (row_live Z od oc pr gen pg enum onto lift ok gu lower sx),?_⟩
  intro gi
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gen
    (gen.upward _ _ gi hb (top _ (gen.proper _ gi).1))
  have ez := ezD gen
  obtain_dep ⟨X,nx⟩ := fibre_name Z pr hb
  obtain_dep ⟨W,nw⟩ := fibre_name Z pg hb
  obtain_dep ⟨B,nb⟩ := fibre_name Z pq hb
  obtain_dep ⟨C',vc⟩ := name_value_l (R := V) (z := D) (U := Ω) nx.1
  obtain_dep ⟨U',vw⟩ := name_value_l (R := V) (z := D) (U := Ω) nw.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := V) (z := D) (U := Ω) nb.1
  obtain_dep ⟨H',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
  have src := rating_domain Z od gen hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nx vc
  have dst := rating_domain Z od gen hb e chk (fun _ _ h => pg.1.input_mem_of_pairMember h) nw vw
  have old := rating_domain Z od gen hb e chk (fun _ _ h => pq.1.input_mem_of_pairMember h) nb vp
  obtain_dep ⟨T',S',O',rt,ot,rs,os,ro,_,_,_,_,_,_,_,_,_,_,_,plan⟩ :=
    view _ gen e chk inj full _ dst _ src _ old _ vt
  obtain_dep ⟨Δ,gg,agreement⟩ := fibre_recovery Z od ou pg gen hb top e chk inj full dst
    (mask_order Z ez e inj full rt) gu lower hd high enum onto
  apply (row_survival Z od oc pr gen hb pg enum onto lift ok e chk inj src
    (mask_order Z ez e inj full rs) dst vt gu lower gg agreement (local_rows ez plan) x).mpr
  exact local_column ez plan gg
    ((old _).mpr ⟨v,pq.1.input_mem_of_pairMember vi,⟨i,vi,gi⟩,rfl⟩)
    ((image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp vx)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
