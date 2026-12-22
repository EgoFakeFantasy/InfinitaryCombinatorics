import Formalizations.UniversalNull.PointName
import Formalizations.UniversalNull.PullDigits
import Formalizations.UniversalNull.OrbitState

/-! A Boolean homomorphism, with no completeness hypothesis, gives one charge name. Every precision has the literal truth digit in every generic extension. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
variable (od : Cond_order_d M D V D) (alg : Cba_d pairs B S z)
    (pos : PositiveCarrier_d pairs B S z D V b)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)

variable (M : Structure.{u}) in
set_predicate ReadsBoolean_d / readsBoolean_m (w D V b A R o h t S) in M :=
  ⟪namedCharge_sat_l(w,D,V,b,A,R,o,t) ∧ ∀ x y, entry_sat_l(x,y,h) →
    ∀ p ∈ D, chargeAt_sat_l(D,V,b,t,x,p) ↔ entry_sat_l(p,y,S)⟫

variable (src : Boolean_d pairs A R o) (hom : Bh_d pairs A R o B S z h)

include Z hw alg pos onto src hom in
theoremₛ boolean_reading :
    ∃ t, ReadsBoolean_d M w D V b A R o h t S ∧
      ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
        Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) →
        ∀ v, valD Ω t v → ∀ x y, ent x y h → ∀ r n k, Entry_d (atD Ω) (e x) r v →
          Entry_d (atD Ω) n k r → (Ω y → k = n) ∧ (¬ Ω y → ∀ i, ¬ (atD Ω).mem i k) := by
  have order := part_order Z alg (U := B) (fun _ h => h) pos.1
  obtain_dep ⟨u,nu,view⟩ := point_name Z hw order alg pos enum onto
  obtain_dep ⟨t,nt,cv,hit⟩ := named_restriction Z order pos.2.2.1 pos.2.2.2
    src alg.toBoolean_d hom nu enum onto
  refine ⟨t,⟨nt,?_⟩,?_⟩
  · exact fun _ _ xy _ hp => (hit _ _ xy _ hp).trans
      (point_hit Z order alg pos enum onto nu view (hom.function.output_mem_of_pairMember xy) hp)
  intro Ω gs e chk inj full v vt x y xy r n k xr nk
  obtain_dep ⟨U,vu⟩ := name_value_l (R := V) (z := D) (U := Ω) nu.1
  obtain_dep ⟨Γ,trace,ok⟩ := view _ gs e chk inj full U vu
  have comp := cv _ gs e chk inj full U v vu vt
  obtain_dep ⟨q,xq,qr⟩ := (comp _ _).mp xr
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) (preserves_zfc_l order Z gs).1
  have fh := check_hom Z (preserves_zfc_l order Z gs) e inj full hom
  have eq := fh.function.1.2 _ _ _ xq ((edge _ _ _).mp xy)
  subst q
  have digits := ok.2.2 _ _ _ _ qr nk
  refine ⟨fun yes => digits.1 ((trace _).mpr ⟨y,yes,rfl⟩),fun no => digits.2 ?_⟩
  intro win
  obtain_dep ⟨p,gp,eq⟩ := (trace _).mp win
  exact no (inj eq ▸ gp)

theoremₛ reading_truth (pos : PositivePart_d M B S z D V)
    (read : ReadsBoolean_d M w D V b A R o h t S)
    (same : ∀ i x y, ent i x I → ent i y K → ent x y h)
    (rangeK : ∀ i y, ent i y K → M.mem y D) : TruthOn_d M D V b I K t := by
  intro i x y ix iy p hp hit
  exact (pos.2 p y).mpr ⟨hp,rangeK _ _ iy,(read.2 _ _ (same _ _ _ ix iy) p hp).mp hit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
