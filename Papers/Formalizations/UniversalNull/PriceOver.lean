import Formalizations.UniversalNull.FibreRead
import Formalizations.UniversalNull.PriceImage
import Formalizations.UniversalNull.FibreExtension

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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (iso : Miso_over_d (atD Ω) N₁ (Gval_d M D V D Ω) (fun x y => ι x = y))

include od oc pr gen hb top iso in
theoremₛ price_over (fa : Fa_d pairs w D V b C S f) :
    ∃ P' S', (∀ y, N₁.mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ ι p = y) ∧
      (∀ p q, N₁.mem (ι p) P' → N₁.mem (ι q) P' →
        (Entry_d N₁ (ι p) (ι q) S' ↔ ent p q S)) ∧
      Cond_order_d N₁ P' S' P' ∧ OrderPrice_d (interp Z') (ι w) P' S' := by
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gen gb
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
  have trace := gname_value_l zf od gen ng vg e chk
  have ez := preserves_zfc_l od Z gen
  obtain_dep ⟨P',read⟩ := quotient_domain Z ez e inj full trace C f
  obtain_dep ⟨S',small,op⟩ := quotient_order Z ez e inj full read oc
  have price := read_paid Z od oc pr gen hb top fa e chk inj full read op small
  obtain_dep ⟨m,rel,mi,mo,over⟩ := iso
  have all x y : N₁.mem y (m x) ↔ ∃ a, (atD Ω).mem a x ∧ m a = y := by
    obtain_dep ⟨u,rfl⟩ := mo y
    exact (rel _ _).symm.trans
      ⟨fun h => ⟨u,h,rfl⟩,fun ⟨t,ht,eq⟩ => mi eq ▸ ht⟩
  have same x : ι x = m (e x) := (over _ _).mp ((gval_check_map_l od zf gen gb e chk _ _).mpr rfl)
  have ord := image_cond_order_l (ZF.modelsKP (ZFC.models_zf_l ez)) Z'.1 m mi all small
  refine ⟨m P',m S',?_,?_,ord,same w ▸ price_image ez Z' m mo rel price⟩
  · intro y
    refine (all _ _).trans ?_
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain_dep ⟨p,hp,ap,rfl⟩ := (read _).mp hv
      exact ⟨p,hp,ap,same _⟩
    rintro ⟨q,hq,aq,rfl⟩
    exact ⟨e q,(read _).mpr ⟨q,hq,aq,rfl⟩,(same _).symm⟩
  intro p q
  rw [same p,same q]
  intro hp hq
  have edge := image_entry_iff_l m mi all (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez))) Z'.1
  exact (edge _ _ _).symm.trans (op _ _ ((rel _ _).mpr hp) ((rel _ _).mpr hq))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
