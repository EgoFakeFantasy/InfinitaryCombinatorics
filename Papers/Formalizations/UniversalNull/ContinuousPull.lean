import Formalizations.UniversalNull.PriceAgreement
import Formalizations.UniversalNull.PullState
import Formalizations.UniversalNull.CheckedHom

/-! Continuity on old directed joins is stable under complete homomorphisms, including the two identifications of a random coordinate. -/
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
open Samples.Pricing

variable (hom : Cbh_d pairs B S z A E o h)

include ba alg hom in
theoremₛ directed_image (sub : M.MemberSubset I B) (dir : Rising_d M I S)
    (sup : Bsup_d pairs B S I x) (xy : ent x y h) :
    ∃ J, M.MemberSubset J A ∧ Rising_d M J E ∧ Bsup_d pairs A E J y ∧
      ∀ a, M.mem a J ↔ ∃ d, M.mem d I ∧ ent d a h := by
  obtainₛ J,img := ⟪a ∈ A | ∃ d ∈ I, entry_sat_l(d,a,h)⟫
  have read a : M.mem a J ↔ ∃ d, M.mem d I ∧ ent d a h :=
    (img _).trans ⟨And.right,fun ⟨d,hd,da⟩ => ⟨hom.function.output_mem_of_pairMember da,d,hd,da⟩⟩
  obtain ⟨up,lo⟩ := hom.sup _ _ _ sub sup xy
  refine ⟨J,fun _ i => ((img _).mp i).1,?_,⟨hom.function.output_mem_of_pairMember xy,?_,?_⟩,read⟩
  · intro a ha b hb
    obtain ⟨d,hd,da⟩ := (read _).mp ha
    obtain ⟨e,he,eb⟩ := (read _).mp hb
    obtain ⟨f,hf,df,ef⟩ := dir _ hd _ he
    obtain ⟨c,_,fc⟩ := hom.function.2.2 _ (sub _ hf)
    exact ⟨c,(read _).mpr ⟨f,hf,fc⟩,
      hom.toBh_d.mono_l pairs alg.toBoolean_d ba.toBoolean_d da fc df,
      hom.toBh_d.mono_l pairs alg.toBoolean_d ba.toBoolean_d eb fc ef⟩
  · intro a ha
    obtain ⟨d,hd,da⟩ := (read _).mp ha
    exact up _ _ hd da
  exact fun a ha high => lo _ ha (fun d c hd dc => high _ ((read c).mpr ⟨d,hd,dc⟩))

include alg ba hom nt in
theoremₛ continuous_pull (ct : ContinuousName Z ord w b A E t)
    (view : NamedCompositeView Z (D := D) (V := R) b t h u) :
    ContinuousName Z ord w b B S u := by
  intro Γ gs e chk inj all g vg I sub dir x sup r l xr hl bound
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  have co := view Γ gs e chk inj all a g va vg
  have fh := check_hom Z (ezD gs) e inj all hom.toBh_d
  have take {d i s} (di : ent d i h) (ds : Entry_d (atD Γ) (e d) s g) :
      Entry_d (atD Γ) (e i) s a := by
    obtain ⟨j,dj,js⟩ := (co _ _).mp ds
    have eq := fh.function.1.2 _ _ _ dj ((image_entry_iff_l e inj all (KP.exists_pair kp)
      (ezD gs).1 _ _ _).mp di)
    exact eq ▸ js
  obtain_dep ⟨y,_,xy⟩ := hom.function.2.2 _ sup.1
  obtain_dep ⟨J,sub',dir',sup',read⟩ := directed_image Z alg ba hom sub dir sup xy
  refine ct Γ gs e chk inj all a va J sub' dir' y sup' _ _ (take xy xr) hl ?_
  intro i hi
  obtain ⟨d,hd,di⟩ := (read _).mp hi
  obtain ⟨s,ds,le⟩ := bound d hd
  exact ⟨s,take di ds,le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
