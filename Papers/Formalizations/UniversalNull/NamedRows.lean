import Formalizations.UniversalNull.DiagonalTruth
import Formalizations.UniversalNull.FibreRefine
import Formalizations.UniversalNull.ProjectionEvent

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

variable (M : Structure.{u}) in
set_predicate AtRow_d / atRow_m (D V b t i u x) in M :=
  ⟪∃ s r, check_sat_l(b,u,s) ∧ check_sat_l(b,x,r) ∧ rel_force_sat_l(D,V,D,t,i,s,r)⟫

def HoldsRow (M : Structure.{u}) (D V b t : M.Domain) (Ω : M.Domain → Prop) (u x : M.Domain) : Prop :=
  ∃ i, Ω i ∧ AtRow_d M D V b t i u x

include od gen in
theoremₛ holds_row (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    {H' : (atD Ω).Domain} (vt : valD Ω t H') (hb : M.mem b D) (u x : M.Domain) :
    HoldsRow M D V b t Ω u x ↔ Entry_d (atD Ω) (e u) (e x) H' := by
  constructor
  · rintro ⟨i,gi,s,r,cs,cr,rel⟩
    exact (rel_force_truth_l od zf gen (chk _ _ cs) (chk _ _ cr) vt).mp ⟨i,gi,rel⟩
  intro hit
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb u
  obtain_dep ⟨r,cr,_⟩ := zf_check_l M zf hb x
  obtain_dep ⟨i,gi,rel⟩ := (rel_force_truth_l od zf gen (chk _ _ cs) (chk _ _ cr) vt).mpr hit
  exact ⟨i,gi,s,r,cs,cr,rel⟩

include Z od hb top nt enum onto in
theoremₛ at_row (hi : M.mem i D) (u x : M.Domain) :
    AtRow_d M D V b t i u x ↔ ∀ Ω, Generic_d M D V D Ω → Ω i → HoldsRow M D V b t Ω u x := by
  refine ⟨fun r _ _ gi => ⟨i,gi,r⟩,?_⟩
  intro rule
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb u
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf hb x
  refine ⟨s,r,cs,cr,RandomInput.forced_relation Z enum onto od hi nt ns nr ?_⟩
  intro Ω gs gi U' X' T' vs vr vt
  have gb := gs.upward _ _ gi hb (top _ hi)
  obtain_dep ⟨e,chk,_,_⟩ := check_map_l od zf gs gb
  rw [qval_unique_l vs (chk _ _ cs),qval_unique_l vr (chk _ _ cr)]
  exact (holds_row Z od gs e chk vt hb _ _).mp (rule _ gs gi)

def Descends (M : Structure.{u}) (D V b t U C f H : M.Domain) : Prop :=
  ∀ u x, Entry_d M u x H ↔ M.mem u U ∧ M.mem x C ∧
    ∀ Ω, Generic_d M D V D Ω → Accepted M f Ω x → HoldsRow M D V b t Ω u x

include od pr hb top nt enum onto in
theoremₛ descend_rows (U : M.Domain) : ∃ H, Descends M D V b t U C f H := by
  obtainₛ A,un := ⟪U ∪ C⟫
  obtainₛ H,graph,rule := ⟪u,x ∈ A | u ∈ U ∧ x ∈ C ∧
    ∃ i, entry_sat_l(x,i,f) ∧ atRow_sat_l(D,V,b,t,i,u,x)⟫ using pairs
  refine ⟨H,fun u x => (rule _ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,_,hu,hx,i,xi,atI⟩
    refine ⟨hu,hx,?_⟩
    rintro Ω gs ⟨j,xj,gj⟩
    exact (at_row Z od hb top nt enum onto (pr.1.output_mem_of_pairMember xi) _ _).mp atI _ gs
      ((pr.1.1.2 _ _ _ xj xi) ▸ gj)
  rintro ⟨hu,hx,ok⟩
  obtain_dep ⟨i,hi,xi⟩ := pr.1.2.2 _ hx
  exact ⟨(un _).mpr (.inl hu),(un _).mpr (.inr hx),hu,hx,i,xi,
    (at_row Z od hb top nt enum onto hi _ _).mpr fun Ω gs gi => ok _ gs ⟨i,xi,gi⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
