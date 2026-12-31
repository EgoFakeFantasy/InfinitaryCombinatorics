import Formalizations.UniversalNull.CrossPrice
import Formalizations.UniversalNull.BoxPrices

/-! Squeeze two readings in different algebras, after restriction to fixed events. Only the first embedding must preserve arbitrary suprema. -/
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
variable (bg : Cba_d pairs C L c) (nv : NamedCharge_d M w D R b C L c v)
    (back : Bh_d pairs B S z C L c k) (hp : M.mem p C) (test : BoxArrow_d pairs B C L k p i)

variable (M : Structure.{u}) in
set_predicate MatchesAt_d / matchesAt_m (D R b t v j i x) in M :=
  ⟪∀ y d, entry_sat_l(x,y,j) → entry_sat_l(x,d,i) → crossPrice_sat_l(D,R,b,t,v,y,d)⟫

local_alias "matchesAt" => MatchesAt_d M D R b t v j i

include ord hb top onto nt nv in
theoremₛ matches_at (fj : fn j B A) (fi : fn i B C) (hx : M.mem x B)
    (nu' : Name_d M D u) (ns : Name_d M D s) (first : viewAlong u)
    (second : NamedCompositeView Z (D := D) (V := R) b v i s) :
    matchesAt x ↔ PriceAgreement Z (D := D) (R := R) b u s x := by
  constructor
  · intro atx Γ gs e chk inj all H K vh vk
    obtain_dep ⟨y,_,xy⟩ := fj.2.2 _ hx
    obtain_dep ⟨d,_,xd⟩ := fi.2.2 _ hx
    obtain_dep ⟨F,vf⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
    obtain_dep ⟨G,vg⟩ := name_value_l (R := R) (z := D) (U := Γ) nv.1
    have left := first Γ gs e chk inj all _ _ vf vh
    have right := second Γ gs e chk inj all _ _ vg vk
    have eq := (cross_price Z ord enum onto hb top nt.1 nv.1).mp (atx _ _ xy xd)
    intro r l xr xl
    exact eq Γ gs e chk inj all F G vf vg _ _
      ((at_composite Z (ezD gs) e inj all fj left xy).mp xr)
      ((at_composite Z (ezD gs) e inj all fi right xd).mp xl)
  intro eq y d xy xd
  apply (cross_price Z ord enum onto hb top nt.1 nv.1).mpr
  intro Γ gs e chk inj all F G vf vg r l yr dl
  obtain_dep ⟨H,vh⟩ := name_value_l (R := R) (z := D) (U := Γ) nu'
  obtain_dep ⟨K,vk⟩ := name_value_l (R := R) (z := D) (U := Γ) ns
  exact eq Γ gs e chk inj all H K vh vk _ _
    ((at_composite Z (ezD gs) e inj all fj (first Γ gs e chk inj all _ _ vf vh) xy).mpr yr)
    ((at_composite Z (ezD gs) e inj all fi (second Γ gs e chk inj all _ _ vg vk) xd).mpr dl)

include hw alg ord onto hb top ba nt ha box bg nv back hp test in
theoremₛ box_squeeze (emb : Cbh_d pairs B S z A E o h)
    (ct : ContinuousName Z ord w b A E t)
    (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (dense : RefinesPositive_d M B S z Q)
    (unit : ∀ x, Bsup_d pairs B S B x → matchesAt x)
    (ok : ∀ x, M.mem x Q → matchesAt x) (hx : M.mem x B) : matchesAt x := by
  obtain_dep ⟨u,nu,first⟩ := composite_name Z ord hb top nt box.1
  obtain_dep ⟨s,ns,second⟩ := composite_name Z ord hb top nv test.1
  have key {y} (hy : M.mem y B) :=
    matches_at Z ord enum onto hb top nt nv box.1 test.1 hy nu ns first second
  have left := box_prices Z alg ord hb top ba nt emb.toBh_d ha box nu first
  have right := box_prices Z alg ord hb top bg nv back hp test ns second
  have continuous := box_continuous Z alg ord ba nt ha box emb ct first
  exact (key hx).mpr (squeeze_names Z hw ord enum onto hb top alg left right continuous
    (fun y full => (key full.1).mp (unit _ full)) sub closed dense
    (fun y h => (key (sub _ h)).mp (ok _ h)) hx)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
