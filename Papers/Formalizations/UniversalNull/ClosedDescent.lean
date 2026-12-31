import Formalizations.UniversalNull.ForcedRows
import Formalizations.UniversalNull.MaskedOrder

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
open Samples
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
local_alias "sees" => HoldsRow M D V b t
variable (lift : Descends M D V b t U C f H)
variable (fr : ForcedRows_d M D V b U T g C S f t)

variable (M : Structure.{u}) in
set_predicate RowDescent_d / rowDescent_m (D V b t U C f H) in M :=
  ⟪∀ u x, entry_sat_l(u,x,H) ↔ u ∈ U ∧ x ∈ C ∧
    ∃ i, entry_sat_l(x,i,f) ∧ atRow_sat_l(D,V,b,t,i,u,x)⟫

include od pr hb top nt enum onto in
theoremₛ row_descent_iff : RowDescent_d M D V b t U C f H ↔ Descends M D V b t U C f H := by
  have same (u x : M.Domain) :
      (M.mem u U ∧ M.mem x C ∧ ∃ i, ent x i f ∧ AtRow_d M D V b t i u x) ↔
        M.mem u U ∧ M.mem x C ∧ ∀ Ω, Generic_d M D V D Ω → liveC Ω x → sees Ω u x := by
    constructor
    · rintro ⟨hu,hx,i,xi,atI⟩
      refine ⟨hu,hx,?_⟩
      intro Ω gs ax
      exact (at_row Z od hb top nt enum onto (pr.1.output_mem_of_pairMember xi) _ _).mp
        atI _ gs ((live_at Z pr xi).mp ax)
    rintro ⟨hu,hx,ok⟩
    obtain_dep ⟨i,hi,xi⟩ := pr.1.2.2 _ hx
    exact ⟨hu,hx,i,xi,(at_row Z od hb top nt enum onto hi _ _).mpr fun Ω gs gi =>
      ok _ gs ⟨i,xi,gi⟩⟩
  exact ⟨fun h u x => (h _ _).trans (same _ _),fun h u x => (h _ _).trans (same _ _).symm⟩

include od pr hb top ou pg fr in
theoremₛ named_fibre_rows (Ω : M.Domain → Prop) (gs : Generic_d M D V D Ω) :
    FibreRows M D V b t U T g C S f Ω := by
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ (gs.proper _ gp).1))
  obtain_dep ⟨W,nw⟩ := fibre_name Z pg hb
  obtain_dep ⟨X,nx⟩ := fibre_name Z pr hb
  obtain_dep ⟨U',vw⟩ := name_value_l (R := V) (z := D) (U := Ω) nw.1
  obtain_dep ⟨C',vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nx.1
  obtain_dep ⟨H',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) fr.1
  have dst := rating_domain Z od gs hb e chk (fun _ _ h => pg.1.input_mem_of_pairMember h) nw vw
  have src := rating_domain Z od gs hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nx vx
  obtain_dep ⟨T',S',rt,_,rs,small,rows⟩ :=
    read_rows Z od pr hb top pg fr _ gs e chk inj full _ dst _ src _ vt
  have ez := ezD gs
  exact row_trace Z od pr gs hb ou pg e chk inj full src (mask_order Z ez e inj full rs)
    small dst (mask_order Z ez e inj full rt) vt rows

include od oc pr hb top ou pg enum onto fr in
theoremₛ closed_descent :
    ∃ H, RowDescent_d M D V b t U C f H ∧ ClosedRows_d M U T C S H := by
  obtain_dep ⟨H,ds⟩ := descend_rows Z od pr hb top fr.1 enum onto U
  have ok := named_fibre_rows Z od pr hb top ou pg fr
  exact ⟨H,(row_descent_iff Z od pr hb top fr.1 enum onto).mpr ds,
    descend_occurrences Z od oc pr pg enum onto ds ok,fun _ _ ux =>
      ⟨((ds _ _).mp ux).1,((ds _ _).mp ux).2.1⟩,
    fun _ _ _ hy yx ux => descend_down Z pr ds ok ux hy yx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
