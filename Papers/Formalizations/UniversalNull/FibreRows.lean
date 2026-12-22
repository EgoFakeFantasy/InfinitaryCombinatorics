import Formalizations.UniversalNull.NamedRows
import Formalizations.UniversalNull.AcceptedDense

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
local_alias "sees" => HoldsRow M D V b t
variable (lift : Descends M D V b t U C f H)

structure FibreRows (M : Structure.{u}) (D V b t U T g C S f : M.Domain)
    (Ω : M.Domain → Prop) : Prop where
  dom : ∀ u x, sees Ω u x → liveU Ω u ∧ liveC Ω x
  total : ∀ u, liveU Ω u → ∃ x, sees Ω u x
  mono : ∀ u v x, M.mem v U → ent u v T → sees Ω u x → sees Ω v x
  down : ∀ u x y, liveC Ω y → ent y x S → sees Ω u x → sees Ω u y
  cmp : ∀ u v x, sees Ω u x → sees Ω v x → Cmp_d M U T U u v
  dense : ∀ E, DenseLabels_d M U T E → ∀ x, liveC Ω x →
    ∃ y u, ent y x S ∧ M.mem u E ∧ sees Ω u y

include pr in
theoremₛ live_mem (hx : liveC Ω x) : M.mem x C := by
  obtain_dep ⟨i,xi,_⟩ := hx
  exact pr.1.input_mem_of_pairMember xi

include pr in
theoremₛ live_at (xi : ent x i f) : liveC Ω x ↔ Ω i := by
  refine ⟨?_,fun gi => ⟨i,xi,gi⟩⟩
  rintro ⟨j,xj,gj⟩
  exact pr.1.1.2 _ _ _ xj xi ▸ gj

include pr gen in
theoremₛ live_up (hx : liveC Ω x) (hy : M.mem y C) (xy : ent x y S) : liveC Ω y := by
  obtain_dep ⟨i,xi,gi⟩ := hx
  obtain_dep ⟨j,hj,yj⟩ := pr.1.2.2 _ hy
  exact ⟨j,yj,gen.upward _ _ gi hj (pr.2.2.1 _ _ _ _ xi yj xy)⟩

include od pr enum onto in
theoremₛ live_exists (hx : M.mem x C) : ∃ Ω, Generic_d M D V D Ω ∧ liveC Ω x := by
  obtain_dep ⟨i,hi,xi⟩ := pr.1.2.2 _ hx
  obtain_dep ⟨Ω,g,gi⟩ := internal_generic_l od enum onto hi (proper Z hi)
  exact ⟨Ω,g,i,xi,gi⟩

include oc pr gen in
theoremₛ live_dense : AcceptsDense M C S f Ω := by
  intro E dense x hx ax
  obtain_dep ⟨i,xi,gi⟩ := ax
  obtainₛ J,cut := ⟪j ∈ D | ∃ y ∈ C, y ∈ E ∧ entry_sat_l(y,x,S) ∧ entry_sat_l(y,j,f)⟫
  obtain_dep ⟨j,gj,hj⟩ := gen.meets _ gi J (by
    intro k ki
    obtain_dep ⟨a,ax,ak⟩ := lift_below Z pr xi ki
    obtain_dep ⟨y,hy,ey,ya⟩ := dense _ ax.1
    obtain_dep ⟨j,jk,yj⟩ := lower_below Z pr ak (d := y) ⟨hy,proper Z hy,ya⟩
    exact ⟨j,jk,(cut _).mpr ⟨jk.1,y,hy,ey,oc.trans _ _ _ hy ax.1 hx ya ax.2.2,yj⟩⟩)
  obtain_dep ⟨_,y,hy,ey,yx,yj⟩ := (cut _).mp hj
  exact ⟨y,hy,ey,yx,j,yj,gj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
