import Formalizations.UniversalNull.DirectedPrice
import Formalizations.UniversalNull.FibreForcing
import Formalizations.UniversalNull.QuotientDomain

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

include hw od oc pr hb top in
theoremₛ fa_by_rows (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (cover : ∀ p, M.mem p C → ∃ n, M.mem n w ∧ ent n p H)
    (live : ∀ Ω, Generic_d M D V D Ω → ∀ n, M.mem n w →
      ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ ent n p H)
    (dir : ∀ Ω, Generic_d M D V D Ω → ∀ n, M.mem n w →
      ∀ p, M.mem p C → Accepted M f Ω p → ent n p H →
      ∀ q, M.mem q C → Accepted M f Ω q → ent n q H →
      ∃ r, M.mem r C ∧ Accepted M f Ω r ∧ ent n r H ∧ ent r p S ∧ ent r q S) :
    Fa_d pairs w D V b C S f := by
  apply force_paid Z od oc pr hb top enum onto
  intro Ω gs e chk inj full Γ trace
  have ez := preserves_zfc_l od Z gs
  have hz := ZFC.models_zf_l ez
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have hw' := image_omega_kp_l e inj full zf (ZF.modelsKP hz) hw
  obtain_dep ⟨X,read⟩ := quotient_domain Z ez e inj full trace C f
  have sub : (atD Ω).MemberSubset X (e C) := by
    intro x hx
    obtain_dep ⟨p,hp,_,rfl⟩ := (read _).mp hx
    exact (image_member_l e inj full).mpr hp
  have oc' := image_cond_order_l kp ez.1 e inj full oc
  obtain_dep ⟨R',res,ox,_⟩ := preord_order_l hz (Q := X) (T := e S)
    ⟨fun _ h => oc'.refl _ (sub _ h),fun _ _ _ h k l => oc'.trans _ _ _ (sub _ h) (sub _ k) (sub _ l)⟩
  refine ⟨X,R',read,fun p q hp hq => (res _ _).trans
    ⟨fun h => (edge _ _ _).mpr h.2.2, fun h => ⟨hp,hq,(edge _ _ _).mp h⟩⟩,ox,?_⟩
  apply directed_price ez hw' ox res (H := e H)
  · intro x hx
    obtain_dep ⟨p,hp,_,rfl⟩ := (read x).mp hx
    obtain_dep ⟨n,hn,np⟩ := cover p hp
    exact ⟨e n,(image_member_l e inj full).mpr hn,(edge _ _ _).mp np⟩
  · intro i hi
    obtain_dep ⟨n,hn,rfl⟩ := (full _ _).mp hi
    obtain_dep ⟨p,hp,ap,np⟩ := live _ gs n hn
    exact ⟨e p,(read _).mpr ⟨p,hp,ap,rfl⟩,(edge _ _ _).mp np⟩
  intro i hi x hx ix y hy iy
  obtain_dep ⟨n,hn,rfl⟩ := (full _ _).mp hi
  obtain_dep ⟨p,hp,ap,rfl⟩ := (read x).mp hx
  obtain_dep ⟨q,hq,aq,rfl⟩ := (read y).mp hy
  obtain_dep ⟨r,hr,ar,nr,rp,rq⟩ := dir _ gs n hn p hp ap ((edge _ _ _).mpr ix)
    q hq aq ((edge _ _ _).mpr iy)
  exact ⟨e r,(read _).mpr ⟨r,hr,ar,rfl⟩,(edge _ _ _).mp nr,(edge _ _ _).mp rp,(edge _ _ _).mp rq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
