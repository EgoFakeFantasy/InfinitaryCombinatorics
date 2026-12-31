import Formalizations.UniversalNull.PlanView
import Formalizations.UniversalNull.LocalSurvivors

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
    (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
    {P' K' : (atD Ω).Domain}
    (old : ∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p P ∧ liveP Ω p ∧ e p = y)
    (rate : RatedOn_d (interp (ezD gen)) (e w) P' (e O) K')
    {N₁ : Structure.{u}} (Z' : N₁.Models ZFC)
    (m : (atD Ω).Domain → N₁.Domain) (mi : Function.Injective m)
    (mf : ∀ x v, N₁.mem v (m x) ↔ ∃ y, (atD Ω).mem y x ∧ m y = v)
    (ι : M.Domain → N₁.Domain) (same : ∀ p, m (e p) = ι p)
    (iso : Miso_over_d (extension_l M zf U T U Γ) N₁ (Gval_d M U T U Γ) (fun p v => ι p = v))

include oc pr hb top ou pg nt enum onto pq view desc gu lower hd high chk inj full old rate mi mf same iso in
theoremₛ plan_over :
    ∃ Y N, (∀ v, N₁.mem v Y ↔ ∃ x, SurvivesRows M C S H Γ x ∧ ι x = v) ∧
      RatedOn_d (interp Z') (ι w) Y (ι S) N ∧ Agrees_d N₁ (m K') (ι J) N := by
  have ez := ezD gen
  obtain_dep ⟨X,nx⟩ := fibre_name Z pr hb
  obtain_dep ⟨W,nw⟩ := fibre_name Z pg hb
  obtain_dep ⟨C',vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nx.1
  obtain_dep ⟨U',vw⟩ := name_value_l (R := V) (z := D) (U := Ω) nw.1
  obtain_dep ⟨H',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
  have src := rating_domain Z od gen hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nx vx
  have dst := rating_domain Z od gen hb e chk (fun _ _ h => pg.1.input_mem_of_pairMember h) nw vw
  obtain_dep ⟨T',S',O',rt,ot,rs,os,ro,_,_,_,_,_,_,_,_,_,_,_,plan⟩ :=
    view _ gen e chk inj full _ dst _ src _ old _ vt
  have op := mask_order Z ez e inj full rs
  have oq := mask_order Z ez e inj full rt
  obtain_dep ⟨Δ,gg,agreement,over⟩ := factor_over Z od ou pg gen hb top e chk inj full dst oq ot
    gu lower hd high enum onto Z' m mi mf ι same iso
  have rows := local_rows ez plan
  obtain ⟨lift,ok⟩ := plan_trace Z od pr hb top ou pg nt enum onto pq view H desc
  have hit := row_survival Z od oc pr gen hb pg enum onto lift ok e chk inj src op dst vt
    gu lower gg agreement rows
  obtain_dep ⟨Y,N,live,nt',ag⟩ := local_survivors ez Z' m mi mf plan ot os gg over
    (rate_for_restriction ez ro rate)
  have sub : N₁.MemberSubset Y (m C') := by
    intro y hy
    obtain_dep ⟨x,sx,rfl⟩ := (live _).mp hy
    exact (mf _ _).mpr ⟨x,sx.1,rfl⟩
  refine ⟨Y,N,?_,?_⟩
  · intro v
    refine (live _).trans ⟨?_,?_⟩
    · rintro ⟨y,sy,rfl⟩
      obtain_dep ⟨x,_,_,rfl⟩ := (src _).mp sy.1
      exact ⟨x,(hit _).mpr sy,(same x).symm⟩
    rintro ⟨x,sx,rfl⟩
    exact ⟨e x,(hit _).mp sx,same x⟩
  rw [← same w,← same S,← same J]
  exact ⟨rated_suborder Z' sub (transfer_restriction ez Z' m mi mf rs) nt',ag⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
