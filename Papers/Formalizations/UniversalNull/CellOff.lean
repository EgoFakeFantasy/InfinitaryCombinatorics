import Formalizations.UniversalNull.CellTruth
import Formalizations.UniversalNull.BandMajorant

/-! Old cell truth kills the part of the mask outside a common condition. This does not require uniform positivity of the mask. -/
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
variable (part : PositivePart_d M A R z C S)
    (left : Projection_d pairs C S P W f) (sec : Section_d pairs C S P W f I)
    (right : Projection_d pairs D V P W g) (sct : Section_d pairs D V P W g K)
    (op : Cond_order_d M P W P) (truth : CellTruth_d pairs D V b A R t a I K)

include hw od alg hb top onto nt ha part left sec right sct op truth in
theoremₛ truth_cell_avoids (ix : ent i x I) (iy : ent i y K)
    (neg : Imp_d pairs A R x z n) (m : Meet_d pairs A R a n d) (hr : M.mem r D)
    (ry : ent r y V) : ¬ ChargeAt_d M D V b t d r := by
  intro pos
  have hd := (part.1 _).mpr ⟨m.1,hit_nonzero Z od hb top nt enum onto hr pos⟩
  obtain_dep ⟨j,hj,dj⟩ := left.1.2.2 _ hd
  obtain_dep ⟨k,hk,rk⟩ := right.1.2.2 _ hr
  obtain_dep ⟨s,hs,js⟩ := sec.1.2.2 _ hj
  obtain_dep ⟨u,_,ju⟩ := sct.1.2.2 _ hj
  obtain_dep ⟨v,sv⟩ := alg.meet _ _ ((part.1 _).mp hs).1 ha
  have ds := ((part.2 _ _).mp ((sec.2.2 _ _ _ _ dj js).mpr (op.refl _ hj))).2.2
  have dv := (sv.2 _ m.1).mpr ⟨ds,(meet_bounds_d pairs alg.order m).1⟩
  have paid := charge_at_mono Z hw od hb top alg nt enum onto hr sv.1 dv pos
  have kj := (sct.2.2 _ _ _ _ rk ju).mp (truth _ _ _ js ju _ sv _ hr paid)
  have ki := (sct.2.2 _ _ _ _ rk iy).mp ry
  obtain_dep ⟨e,he,ed,ek⟩ := left.2.2.2 _ _ dj _ hk kj
  have ex := ((part.2 _ _).mp ((sec.2.2 _ _ _ _ ek ix).mpr ki)).2.2
  obtain ⟨ha',ne⟩ := (part.1 _).mp he
  have en := alg.order.trans _ _ _ ha' m.1 neg.1 ((part.2 _ _).mp ed).2.2
    (meet_bounds_d pairs alg.order m).2
  exact ne (alg.toBoolean_d.disjoint_l pairs ((part.1 _).mp (sec.1.output_mem_of_pairMember ix)).1 ha' neg ex en)

include hw od alg hb top onto nt ha part left sec right sct op truth in
theoremₛ truth_cell_off (ix : ent i x I) (iy : ent i y K)
    (neg : Imp_d pairs A R x z n) (m : Meet_d pairs A R a n d)
    {Ω : M.Domain → Prop} (gs : Generic_d M D V D Ω) (gy : Ω y)
    (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    {F' : (atD Ω).Domain} (vt : valD Ω t F') : ¬ ChargeHit_d (atD Ω) F' (e d) := by
  intro pos
  obtain_dep ⟨p,gp,hit⟩ := (charge_hit_truth Z od gs hb e chk d vt).mpr pos
  obtain_dep ⟨r,gr,rp,ry⟩ := gs.directed _ _ gp gy
  have hr := (gs.proper _ gr).1
  exact truth_cell_avoids Z hw od alg hb top enum onto nt ha part left sec right sct op truth
    ix iy neg m hr ry (charge_below Z od hb top nt enum onto (gs.proper _ gp).1 hr rp hit)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
