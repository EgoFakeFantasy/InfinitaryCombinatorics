import Formalizations.UniversalNull.CellName
import Formalizations.UniversalNull.CarriedDense

/-! Truth restricted to a cell is equivalent to truth for its local charge. Dense tests suffice, and no choices of local charges have to be transported. -/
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
variable (od : Cond_order_d M D V D) (alg : Cba_d pairs A R z)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Average
variable (nt : NamedCharge_d M w D V b A R z t)
variable (ha : M.mem a A) (live : ChargeAt_d M D V b t a b)
    (nu : NamedCharge_d M w D V b A R z u)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate CellHits_d / cellHits_m (D V b A R t a u) in M using I₀ :=
  ⟪∀ x ∈ A, ∀ d, BooleanZF.meet_sat_d(A,R,x,a,d) → ∀ p ∈ D,
    (chargeAt_sat_l(D,V,b,u,x,p) ↔ chargeAt_sat_l(D,V,b,t,d,p))⟫

set_predicate CellCarries_d / cellCarries_m (D V b A R z t a x p) in M using I₀ :=
  ⟪∀ n d, BooleanZF.imp_sat_l(A,R,x,z,n) → BooleanZF.meet_sat_d(A,R,n,a,d) →
    ∀ r ∈ D, entry_sat_l(r,p,V) → ¬ chargeAt_sat_l(D,V,b,t,d,r)⟫

set_predicate CellTruth_d / cellTruth_m (D V b A R t a I K) in M using I₀ :=
  ⟪∀ i x y, entry_sat_l(i,x,I) → entry_sat_l(i,y,K) → ∀ d, BooleanZF.meet_sat_d(A,R,x,a,d) →
    ∀ p ∈ D, chargeAt_sat_l(D,V,b,t,d,p) → entry_sat_l(p,y,V)⟫
end

variable (test : CellHits_d pairs D V b A R t a u)

include hw od alg hb top onto nu ha test in
theoremₛ cell_carries (hx : M.mem x A) (hp : M.mem p D) :
    CellCarries_d pairs D V b A R z t a x p ↔ CarriesAt_d M D V b A R u x p := by
  constructor
  · intro off
    obtain_dep ⟨n,neg⟩ := alg.imp _ _ hx alg.bot_mem
    obtain_dep ⟨d,m⟩ := alg.meet _ _ neg.1 ha
    exact carries_of_neg Z hw od alg hb top enum onto nu hp hx neg
      (fun r hr rp yes => off _ _ neg m r hr rp ((test _ neg.1 _ m r hr).mp yes))
  intro carry n d neg m r hr rp yes
  exact carries_neg Z od alg hb top enum onto nu carry hx neg hr rp ((test _ neg.1 _ m r hr).mpr yes)

include hw od alg hb top onto nt in
theoremₛ cell_of_carries (hx : M.mem x A) (carry : CarriesAt_d M D V b A R t x p) :
    CellCarries_d pairs D V b A R z t a x p := by
  intro n d neg m r hr rp hit
  exact carries_neg Z od alg hb top enum onto nt carry hx neg hr rp
    (charge_at_mono Z hw od hb top alg nt enum onto hr neg.1 (meet_bounds_d pairs alg.order m).1 hit)

variable (part : PositivePart_d M A R z C S)
    (left : Projection_d pairs C S P W f) (sec : Section_d pairs C S P W f I)
    (right : Projection_d pairs D V P W g) (sct : Section_d pairs D V P W g K)
    (fixed : Cba_d pairs B L o) (pp : PositivePart_d M B L o P W)

include alg ha test part sec in
theoremₛ cell_truth : CellTruth_d pairs D V b A R t a I K ↔ TruthOn_d M D V b I K u := by
  have mem i x (ix : ent i x I) := ((part.1 _).mp (sec.1.output_mem_of_pairMember ix)).1
  constructor
  · intro law i x y ix iy p hp hit
    obtain_dep ⟨d,m⟩ := alg.meet _ _ (mem i x ix) ha
    exact law i x y ix iy d m p hp ((test _ (mem i x ix) d m p hp).mp hit)
  intro truth i x y ix iy d m p hp hit
  exact truth i x y ix iy p hp ((test _ (mem i x ix) d m p hp).mpr hit)

include hw od alg hb top onto nt ha live part left sec right sct fixed pp in
theoremₛ cell_dense
    (dense : ∀ q, M.mem q P → ∃ i, M.mem i P ∧ ent i q W ∧
      ∀ x y, ent i x I → ent i y K → CellCarries_d pairs D V b A R z t a x y) :
    CellTruth_d pairs D V b A R t a I K := by
  obtain_dep ⟨u,nu,cut⟩ := cell_name Z hw od alg hb top enum onto nt live
  apply (cell_truth Z alg ha cut part sec).mpr
  apply carried_dense Z od hb top enum onto nu part left sec right sct fixed pp
  intro q hq
  obtain_dep ⟨i,hi,iq,ok⟩ := dense _ hq
  refine ⟨i,hi,iq,?_⟩
  intro x y ix iy
  exact (cell_carries Z hw od alg hb top enum onto ha nu cut
    ((part.1 _).mp (sec.1.output_mem_of_pairMember ix)).1
    (sct.1.output_mem_of_pairMember iy)).mp (ok _ _ ix iy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
