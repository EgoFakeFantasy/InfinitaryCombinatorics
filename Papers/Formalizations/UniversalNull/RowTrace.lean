import Formalizations.UniversalNull.RowDescent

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
variable (ok : ∀ Ω, Generic_d M D V D Ω → FibreRows M D V b t U T g C S f Ω)
variable (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
    {P' S' U' T' H' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p C ∧ liveC Ω p ∧ e p = y)
    (op : ∀ p q, (atD Ω).mem (e p) P' → (atD Ω).mem (e q) P' →
      (Entry_d (atD Ω) (e p) (e q) S' ↔ ent p q S))
    (small : Cond_order_d (atD Ω) P' S' P')
    (dst : ∀ y, (atD Ω).mem y U' ↔ ∃ p, M.mem p U ∧ liveU Ω p ∧ e p = y)
    (oq : ∀ p q, (atD Ω).mem (e p) U' → (atD Ω).mem (e q) U' →
      (Entry_d (atD Ω) (e p) (e q) T' ↔ ent p q T))
    (vt : valD Ω t H')

variable (M : Structure.{u}) in
set_predicate ClosedRows_d / closedRows_m (U T C S H) in M :=
  ⟪occurrences_sat_l(U,T,C,S,H) ∧ (∀ u x, entry_sat_l(u,x,H) → u ∈ U ∧ x ∈ C) ∧
    ∀ u x y, y ∈ C → entry_sat_l(y,x,S) → entry_sat_l(u,x,H) → entry_sat_l(u,y,H)⟫

include od pr gen hb ou pg chk inj full src op small dst oq vt in
theoremₛ row_trace (rows : ClosedRows_d (atD Ω) U' T' P' S' H') :
    FibreRows M D V b t U T g C S f Ω := by
  have toH := holds_row Z od gen e chk vt hb
  have lo u (h : liveU Ω u) := (dst _).mpr ⟨u,live_mem Z pg h,h,rfl⟩
  have hi x (h : liveC Ω x) := (src _).mpr ⟨x,live_mem Z pr h,h,rfl⟩
  have dom u x (ux : sees Ω u x) : liveU Ω u ∧ liveC Ω x := by
    obtain ⟨hu,hx⟩ := rows.2.1 _ _ ((toH _ _).mp ux)
    obtain_dep ⟨v,_,av,vu⟩ := (dst _).mp hu
    obtain_dep ⟨y,_,ay,yx⟩ := (src _).mp hx
    exact ⟨inj vu ▸ av,inj yx ▸ ay⟩
  refine ⟨dom,?_,?_,?_,?_,?_⟩
  · intro u au
    obtain_dep ⟨x,hx,ux⟩ := rows.1.1 _ (lo _ au)
    obtain_dep ⟨y,_,_,rfl⟩ := (src _).mp hx
    exact ⟨y,(toH _ _).mpr ux⟩
  · intro u v x hv uv ux
    obtain ⟨au,ax⟩ := dom _ _ ux
    have av := live_up Z pg gen au hv uv
    exact (toH _ _).mpr (rows.1.2.1 _ (lo _ au) _ (lo _ av)
      ((oq _ _ (lo _ au) (lo _ av)).mpr uv) _ (hi _ ax) ((toH _ _).mp ux))
  · intro u x y ay yx ux
    have ax := (dom _ _ ux).2
    exact (toH _ _).mpr (rows.2.2 _ _ _ (hi _ ay) ((op _ _ (hi _ ay) (hi _ ax)).mpr yx)
      ((toH _ _).mp ux))
  · intro u v x ux vx
    obtain ⟨au,ax⟩ := dom _ _ ux
    have av := (dom _ _ vx).1
    have hx := hi _ ax
    obtain_dep ⟨r,ru,rv⟩ := rows.1.2.2.1 _ (lo _ au) _ (lo _ av) _ hx _ hx
      ((toH _ _).mp ux) ((toH _ _).mp vx)
      ⟨_,below_refl_l small hx (proper (ezD gen) hx),small.refl _ hx⟩
    obtain_dep ⟨j,hj,_,rfl⟩ := (dst _).mp ru.1
    exact ⟨j,⟨hj,proper Z hj,(oq _ _ ru.1 (lo _ au)).mp ru.2.2⟩,(oq _ _ ru.1 (lo _ av)).mp rv⟩
  intro E dense x ax
  have d := transfer_dense e inj full (live_dense Z ou pg gen) dense dst oq
  obtain_dep ⟨y,hy,yx,u,hu,eu,uy⟩ := rows.1.2.2.2 _ d _ (hi _ ax)
  obtain_dep ⟨q,_,_,rfl⟩ := (src _).mp hy
  obtain_dep ⟨v,_,_,rfl⟩ := (dst _).mp hu
  exact ⟨q,v,(op _ _ hy (hi _ ax)).mp yx,(image_member_l e inj full).mp eu,(toH _ _).mpr uy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
