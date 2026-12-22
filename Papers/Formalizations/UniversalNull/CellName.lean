import Formalizations.UniversalNull.CellSupport
import Formalizations.UniversalNull.NameChoice
import Formalizations.UniversalNull.ForceCharge
import Formalizations.UniversalNull.CheckedRow

/-! Choose the local charges uniformly over the forcing extension. The resulting truth test at each condition is exact on meets with the cell. -/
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
open YesMetaZFC.SetTheory.InnerModel

include Z od hb in
theoremₛ pick_over_name {n : Nat} (φ : Formula 1 (n+2)) (fc : φ.FreeClosed)
    (row : Fin n → M.Domain) (name : Name_d M D t) :
    ∃ u, Name_d M D u ∧ ∀ Ω, Generic_d M D V D Ω →
      ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
      ∀ v s, valD Ω t v → valD Ω u s → ∀ η : Env (atD Ω) (n+1),
      η.bound = Surface.sp_cons v (e ∘ row) →
      (∃ y, Formula.satisfies (η.push y) φ) → Formula.satisfies (η.push s) φ := by
  obtain_dep ⟨ρ,checks,names⟩ := check_env_l zf hb row
  let choice : UnarySchema (n+1) := {code := closedₛ[fc] φ}
  have eq : choice.code.erase = φ := Definitional.ClosedFormula.erase_of_open φ fc
  obtain_dep ⟨u,nu,pick⟩ := choose_value Z od choice (ρ.push t)
    (Fin.cases name (fun i => names (.bound i)))
  refine ⟨u,nu,?_⟩
  intro Ω gs e chk v s tv us η bound
  have vals : ∀ i, valD Ω ((ρ.push t).bound i) (η.bound i) := by
    rw [bound]
    exact Fin.cases tv (fun i => chk _ _ (checks i))
  have out := pick _ gs η vals s us
  rwa [eq] at out

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CellChoice_d / cellChoice_m (g f w A R z a) bound in M using I₀ :=
  ⟪localCharge_sat_l(w,A,R,z,f,a,g)⟫

variable (ha : M.mem a A) (all : ChargeAt_d M D V b t a b)
include hw od alg hb top onto nt all in
theoremₛ cell_name :
    ∃ u, NamedCharge_d M w D V b A R z u ∧
      ∀ x, M.mem x A → ∀ d, Meet_d pairs A R x a d → ∀ p, M.mem p D →
        (ChargeAt_d M D V b u x p ↔ ChargeAt_d M D V b t d p) := by
  let data : Fin 5 → M.Domain := Surface.sp_cons w (Surface.sp_cons A (Surface.sp_cons R (Surface.sp_cons z (Surface.sp_cons a (Fin.elim0)))))
  obtain_dep ⟨u,nu,pick⟩ := pick_over_name Z od hb cellChoice_m cellChoice_m_freeClosed data nt.1
  have ok Ω (gs : Generic_d M D V D Ω) (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
      (inj : Function.Injective e)
      (full : ∀ y h, (atD Ω).mem h (e y) ↔ ∃ x, M.mem x y ∧ e x = h)
      (v s) (tv : valD Ω t v) (us : valD Ω u s) :
      LocalCharge_d (interp (ezD gs)) (e w) (e A) (e R) (e z) v (e a) s := by
    let η : Env (atD Ω) 6 := ⟨Surface.sp_cons v (e ∘ data),fun _ => v⟩
    have zz := ezD gs
    have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
    have ba := (boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full alg)
    obtain_dep ⟨g,good⟩ := local_charge zz hn ba (read_charge Z od gs hb top e chk nt tv)
      ((charge_hit_truth Z od gs hb e chk a tv).mp ⟨b,by
        obtain_dep ⟨p,gp⟩ := gs.inhabited
        exact gs.upward _ _ gp hb (top _ (gs.proper _ gp).1),all⟩)
    exact (cellChoice_sat_l (interp zz) zz.1 (η.push s)).mp
      (pick _ gs e chk v s tv us η rfl ⟨g,(cellChoice_sat_l (interp zz) zz.1 (η.push g)).mpr good⟩)
  refine ⟨u,force_charge Z od hb top enum onto nu ?_,?_⟩
  · intro Ω gs e chk inj full s us
    obtain_dep ⟨v,tv⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
    exact (ok _ gs e chk inj full _ _ tv us).1
  intro x hx d m p hp
  rw [must_hit Z od hb top enum onto nu hp,must_hit Z od hb top enum onto nt.1 hp]
  constructor
  · intro test Ω gs gp e chk inj full v tv
    obtain_dep ⟨s,us⟩ := name_value_l (R := V) (z := D) (U := Ω) nu
    exact ((ok _ gs e chk inj full _ _ tv us).2 _ ((image_member_l e inj full).mpr hx) _
      (Birth.checked_meet Z (ezD gs) e inj full m)).mp (test _ gs gp e chk inj full _ us)
  intro test Ω gs gp e chk inj full s us
  obtain_dep ⟨v,tv⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  exact ((ok _ gs e chk inj full _ _ tv us).2 _ ((image_member_l e inj full).mpr hx) _
    (Birth.checked_meet Z (ezD gs) e inj full m)).mpr (test _ gs gp e chk inj full _ tv)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
