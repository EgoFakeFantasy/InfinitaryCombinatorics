import Formalizations.UniversalNull.FaRestriction
import Formalizations.UniversalNull.RandomFibreMap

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

include Z in
theoremₛ change_source (map : Dmap_d X S C D V D F)
    (sub : M.MemberSubset X C) (res : Restricted_d M X S R) :
    Dmap_d X R X D V D F := by
  have valid x y (xy : ent x y F) := (map.domain _ _ xy).1.1
  refine ⟨fun p hp _ => map.total p hp (proper Z (sub _ hp)),
    fun p x px => ⟨⟨valid _ _ px,proper Z (valid _ _ px)⟩,(map.domain p x px).2⟩,
    map.functional,?_,?_,map.dense⟩
  · exact fun p q x y px qy pq => map.mono _ _ _ _ px qy ((res _ _).mp pq).2.2
  intro p q x y px qy cmp
  obtain_dep ⟨r,rp,rq⟩ := map.compat _ _ _ _ px qy cmp
  exact ⟨r,⟨rp.1,proper Z rp.1,(res _ _).mpr ⟨rp.1,valid _ _ px,rp.2.2⟩⟩,
    (res _ _).mpr ⟨rp.1,valid _ _ qy,rq⟩⟩

open RandomInput

include od oc pr top in
theoremₛ fa_step (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (step : Two_step_d M D V D b A T W C S) (nt : Name_d M D T)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (paid : ∀ Ω, ∀ gs : Generic_d M D V D Ω, Ω b →
      ∀ e : M.Domain → (atD Ω).Domain, (∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x)) →
      Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
      ∀ A' T', Qval_d M D V D Ω A A' → Qval_d M D V D Ω T T' →
        Cond_order_d (atD Ω) A' T' A' ∧ OrderPrice_d (interp (preserves_zfc_l od Z gs)) (e w) A' T') :
    Fa_d pairs w D V b C S f := by
  apply force_paid Z od oc pr step.base top enum onto
  intro Ω gen e chk inj full Γ trace
  have ez := preserves_zfc_l od Z gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp step.base (top p (gen.proper p gp).1)
  obtain_dep ⟨A',va⟩ := name_value_l (R := V) (z := D) (U := Ω)
    (show Name_d M D A from ⟨W,step.root,step.closed⟩)
  obtain_dep ⟨T',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
  obtain ⟨ot,price⟩ := paid _ gen gb e chk inj full _ _ va vt
  obtain_dep ⟨X,F,cut,_,map,_⟩ := evaluated_map Z od gen step gb e inj full trace va chk oc vt ot
  have read y : (atD Ω).mem y X ↔ ∃ x, M.mem x C ∧ Accepted M f Ω x ∧ e x = y := by
    refine (cut _).trans ?_
    constructor
    · rintro ⟨yc,i,gi,s,ys⟩
      obtain_dep ⟨x,hx,rfl⟩ := (full _ _).mp yc
      obtain_dep ⟨a,t,xt,rfl,rfl⟩ := image_kpair_pull_l kp ez.1 e inj full ys
      obtain_dep ⟨p,gp,eq⟩ := (trace _).mp gi
      exact ⟨x,hx,⟨a,(coord _ _).mpr ⟨hx,t,xt⟩,inj eq ▸ gp⟩,rfl⟩
    rintro ⟨x,hx,⟨a,xa,ga⟩,rfl⟩
    obtain_dep ⟨_,s,xs⟩ := (coord _ _).mp xa
    exact ⟨(image_member_l e inj full).mpr hx,e a,(trace _).mpr ⟨a,ga,rfl⟩,e s,
      image_kpair_l e full xs⟩
  have sub : (atD Ω).MemberSubset X (e C) := fun _ hx => ((cut _).mp hx).1
  have oc' := image_cond_order_l kp ez.1 e inj full oc
  obtain_dep ⟨R',res,ox,_⟩ := preord_order_l (ZFC.models_zf_l ez) (Q := X) (T := e S)
    ⟨fun _ h => oc'.refl _ (sub _ h),fun _ _ _ h k l => oc'.trans _ _ _ (sub _ h) (sub _ k) (sub _ l)⟩
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have op p q (hp : (atD Ω).mem (e p) X) (hq : (atD Ω).mem (e q) X) :
      Entry_d (atD Ω) (e p) (e q) R' ↔ ent p q S :=
    (res _ _).trans ⟨fun h => (edge _ _ _).mpr h.2.2, fun h => ⟨hp,hq,(edge _ _ _).mp h⟩⟩
  have m := change_source ez map (fun x hx => ((cut _).mp hx).1) res
  exact ⟨X,R',read,op,ox,(price_by_dense ez ox ot m).mpr price⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
