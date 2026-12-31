import Formalizations.UniversalNull.PriceComposite
import Formalizations.UniversalNull.ContinuousPull
import Formalizations.UniversalNull.SqueezeNames

/-! Restriction to a box preserves finite additivity, and preserves directed continuity on the complete side. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Compression
local_alias "agreeAt" => PriceAgreement Z (D := D) (R := R) b t u
variable (hom : Bh_d pairs B S z A E o h) (ha : M.mem a A) (box : BoxArrow_d pairs B A E h a j)
local_alias "viewAlong" => NamedCompositeView Z (D := D) (V := R) b t j

include Z in
theoremₛ at_composite {N : Structure.{u}} (zz : N.Models ZFC) (e : M.Domain → N.Domain)
    (inj : Function.Injective e) (all : ∀ x y, N.mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
    {F G r : N.Domain} (fj : fn j B A) (co : Composite_d N (e j) F G) (xy : ent x y j) :
    Entry_d N (e x) r G ↔ Entry_d N (e y) r F := by
  have ff : N.IsSetFunctionFromTo (interp zz) (e j) (e B) (e A) := image_function_l e inj all fj
  have eq := (image_entry_iff_l e inj all (KP.exists_pair kp) zz.1 _ _ _).mp xy
  rw [co]
  exact ⟨fun ⟨v,xv,vr⟩ => ff.1.2 _ _ _ xv eq ▸ vr,fun yr => ⟨_,eq,yr⟩⟩

include alg ba hom ha box hb top nt in
theoremₛ box_prices (name : Name_d M D u) (view : viewAlong u) :
    AdditiveName Z ord w b B S z u := by
  refine ⟨name,?_⟩
  intro Γ gs e chk inj all F vf
  obtain_dep ⟨H,vh⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  have ch := read_charge Z ord gs hb top e chk nt vh
  have co := view Γ gs e chk inj all H F vh vf
  have take {x r} (xr : Entry_d (atD Γ) (e x) r F) :
      ∃ y, ent x y j ∧ Entry_d (atD Γ) (e y) r H := by
    obtain ⟨a,xa,ar⟩ := (co _ _).mp xr
    obtain_dep ⟨d,y,dy,dx,rfl⟩ := image_entry_pull_l kp (ezD gs).1 e inj all xa
    obtain rfl := inj dx
    exact ⟨y,dy,ar⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain_dep ⟨y,hy,xy⟩ := box.1.2.2 _ hx
    obtain_dep ⟨r,_,yr⟩ := ch.1.choose_spec.2.2.2 _ ((image_member_l e inj all).mpr hy)
    exact ⟨r,(at_composite Z (ezD gs) e inj all box.1 co xy).mpr yr⟩
  · intro x r xr
    obtain_dep ⟨_,_,yr⟩ := take xr
    exact (ch.2.1 _ _ yr).1
  intro x y d r s l xr ys dl dis join
  obtain_dep ⟨X,xx,hr⟩ := take xr
  obtain_dep ⟨Y,yy,hs⟩ := take ys
  obtain_dep ⟨T,dt,hl⟩ := take dl
  have sp := box_split Z alg ba hom ha box xx yy dt dis join
  exact ch.2.2 _ _ _ _ _ _ hr hs hl (Birth.checked_meet Z (ezD gs) e inj all sp.1)
    (transfer_join Z (ezD gs) e inj all sp.2)

include alg ba ha box nt in
theoremₛ box_continuous (emb : Cbh_d pairs B S z A E o h)
    (ct : ContinuousName Z ord w b A E t) (view : viewAlong u) :
    ContinuousName Z ord w b B S u := by
  intro Γ gs e chk inj all F vf I sub dir x sup r l xr hl bound
  obtain_dep ⟨H,vh⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  have co := view Γ gs e chk inj all H F vh vf
  obtain_dep ⟨u,_,xu⟩ := box.1.2.2 _ sup.1
  obtain_dep ⟨y,xy,m⟩ := (box.2 _ _).mp xu
  obtain_dep ⟨J,sub',dir',sup',read⟩ := directed_image Z alg ba emb sub dir sup xy
  obtain_dep ⟨K,cut,rise,high⟩ := cap_directed Z ba ha sub' dir' sup' m
  have rest : M.MemberSubset K A := by
    intro v hv
    obtain_dep ⟨_,_,p⟩ := (cut _).mp hv
    exact p.1
  refine ct Γ gs e chk inj all H vh K rest rise u high _ _
    ((at_composite Z (ezD gs) e inj all box.1 co xu).mp xr) hl ?_
  intro v hv
  obtain_dep ⟨d,hd,q⟩ := (cut _).mp hv
  obtain_dep ⟨p,hp,pd⟩ := (read _).mp hd
  obtain_dep ⟨s,ps,le⟩ := bound _ hp
  exact ⟨s,(at_composite Z (ezD gs) e inj all box.1 co ((box.2 _ _).mpr ⟨d,pd,q⟩)).mp ps,le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
