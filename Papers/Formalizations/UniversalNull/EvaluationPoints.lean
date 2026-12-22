import Formalizations.UniversalNull.FaStep
import Formalizations.UniversalNull.PointsAfter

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
open RandomInput
variable (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    (inj : Function.Injective e) (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
    {U' S' A' T' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y U' ↔ ∃ u, M.mem u C ∧ Accepted M f Ω u ∧ e u = y)
    (rs : Restricted_d (atD Ω) U' (e S) S')
    (step : Two_step_d M D V D b A T W C S)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (va : valD Ω A A') (vt : valD Ω T T') (ot : Cond_order_d (atD Ω) A' T' A')
local_alias "nen" => Entry_d (atD Ω)

include od oc gen top chk inj full src rs step coord va vt ot in
theoremₛ evaluation_points {B' O' z' X' t' : (atD Ω).Domain}
    (ht : (atD Ω).mem t' A') (high : ∀ i, (atD Ω).mem i A' → nen i t' T')
    (reg : Regular_d (atD Ω) A' T' B' O' z') (alg : BooleanZF.Cba_d (interp (ezD gen)) B' O' z')
    (pos : ∀ x, (atD Ω).mem x X' ↔ (atD Ω).mem x B' ∧ x ≠ z') :
    ∃ k, PointMap_d (interp (ezD gen)) U' S' X' O' A' k ∧
      ∀ u p s y i, M.mem u C → Ω p → KPair_d M u p s → valD Ω s y →
        (nen (e u) i k ↔ Rpr_d A' T' A' y i) := by
  have ez := ezD gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp step.base (top p (gen.proper p gp).1)
  obtain_dep ⟨r,nr⟩ := gname_exists_l zf step.base
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) nr.1
  have trace := gname_value_l zf od gen nr vg e chk
  obtain_dep ⟨X,F,cut,_,map,_,law⟩ :=
    evaluated_map_graph Z od gen step gb e inj full trace va chk oc vt ot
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
  have eq := ez.1.eq_of_same_members X U' fun x => (read x).trans (src x).symm
  subst X
  have m := change_source ez map (fun x hx => ((cut _).mp hx).1) rs
  obtain_dep ⟨k,pt,rep⟩ := points_after ez ot ht high reg alg pos m
  exact ⟨k,pt,fun u p s y i hu gp us sy =>
    rep _ _ _ ((law _ _).mpr ⟨u,p,s,hu,gp,us,rfl,sy⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
