import Formalizations.UniversalNull.RowCompatibility
import Formalizations.UniversalNull.RowTrace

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
variable {Γ : M.Domain → Prop} (gu : Generic_d M U T U Γ)
    (lower : projected M D V g Γ = Ω)

def SurvivesRows (M : Structure.{u}) (C S H : M.Domain) (Γ : M.Domain → Prop) (x : M.Domain) : Prop :=
  M.mem x C ∧ ∀ u, Γ u → ∃ y, Entry_d M y x S ∧ Entry_d M u y H

include od oc pr gen pg enum onto lift ok gu lower in
theoremₛ row_live (sx : SurvivesRows M C S H Γ x) : liveC Ω x := by
  obtain_dep ⟨u,hu⟩ := gu.inhabited
  obtain_dep ⟨y,yx,uy⟩ :=
    (descend_compatible Z od oc pr gen pg enum onto lift ok gu lower sx.1).mp sx.2 _ hu
  exact live_up Z pr gen ((ok _ gen).dom _ _ uy).2 sx.1 yx

include od oc pr gen pg hb enum onto lift ok chk inj src op dst vt gu lower in
theoremₛ row_survival {Δ : (atD Ω).Domain → Prop} (gg : Generic_d (atD Ω) U' T' U' Δ)
    (agreement : ∀ u, Δ (e u) ↔ Γ u)
    (rows : ClosedRows_d (atD Ω) U' T' P' S' H') (x : M.Domain) :
    SurvivesRows M C S H Γ x ↔ SurvivesRows (atD Ω) P' S' H' Δ (e x) := by
  have view := holds_row Z od gen e chk vt hb
  constructor
  · intro sx
    have hx := (src _).mpr ⟨x,sx.1,row_live Z od oc pr gen pg enum onto lift ok gu lower sx,rfl⟩
    refine ⟨hx,?_⟩
    intro q hq
    obtain_dep ⟨u,_,_,rfl⟩ := (dst _).mp (gg.proper _ hq).1
    obtain_dep ⟨y,yx,uy⟩ := (descend_compatible Z od oc pr gen pg enum onto lift ok gu lower
      sx.1).mp sx.2 _ ((agreement _).mp hq)
    have hit := (view _ _).mp uy
    exact ⟨e y,(op _ _ (rows.2.1 _ _ hit).2 hx).mpr yx,hit⟩
  rintro ⟨hx,sx⟩
  obtain_dep ⟨v,hv,_,eq⟩ := (src _).mp hx
  have m : M.mem x C := (inj eq) ▸ hv
  refine ⟨m,(descend_compatible Z od oc pr gen pg enum onto lift ok gu lower m).mpr ?_⟩
  intro u hu
  obtain_dep ⟨q,qx,uq⟩ := sx _ ((agreement _).mpr hu)
  have hq := (rows.2.1 _ _ uq).2
  obtain_dep ⟨y,_,_,rfl⟩ := (src _).mp hq
  exact ⟨y,(op _ _ hq hx).mp qx,(view _ _).mpr uq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
