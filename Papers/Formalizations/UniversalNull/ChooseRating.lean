import Formalizations.UniversalNull.ReadRating
import Formalizations.UniversalNull.RateAgreement
import Formalizations.UniversalNull.NameChoice

/-! The maximum principle chooses one state name that works in all lower generic extensions and agrees with the prescribed table. -/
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

def extendChoice : UnarySchema 5 := {code := closedₛ[extendTest_m_freeClosed] extendTest_m}

def CanExtend (w b C S f t L : M.Domain) : Prop :=
  ∀ Ω, ∀ g : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain,
    (∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)) →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ X, (∀ y, (atD Ω).mem y X ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y) →
    ∀ H, valD Ω t H → ∃ K, RatedOn_d (interp (ezD g)) (e w) X (e S) K ∧ Agrees_d (atD Ω) H (e L) K

include pr hb top in
theoremₛ choose_rating (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nt : Name_d M D t) (ok : CanExtend Z od w b C S f t L) :
    ∃ u, NamedRate_d M w D V b C S f u ∧ NamedAgreement_d M D V b t L u := by
  obtain_dep ⟨A,nm⟩ := fibre_name Z pr hb
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb L
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  let ρ : Env M 5 := ⟨Surface.sp_cons t (Surface.sp_cons l (Surface.sp_cons A (Surface.sp_cons s (Surface.sp_cons k (Fin.elim0))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nt (Fin.cases nl (Fin.cases nm.1 (Fin.cases ns (Fin.cases nk (fun i => i.elim0)))))
  obtain_dep ⟨u,nu,pick⟩ := choose_value Z od extendChoice ρ names
  have out (Ω) (gs : Generic_d M D V D Ω) (e : M.Domain → (atD Ω).Domain)
      (chk : chkD Ω e) (inj : Function.Injective e)
      (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
      (X H K) (vx : valD Ω A X) (vh : valD Ω t H) (vk : valD Ω u K) :
      RatedOn_d (interp (ezD gs)) (e w) X (e S) K ∧ Agrees_d (atD Ω) H (e L) K := by
    have src := rating_domain Z od gs hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nm vx
    let η : Env (atD Ω) 5 := ⟨Surface.sp_cons H (Surface.sp_cons (e L) (Surface.sp_cons X (Surface.sp_cons (e S) (Surface.sp_cons (e w) (Fin.elim0))))),fun _ => X⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
      Fin.cases vh (Fin.cases (chk _ _ cl) (Fin.cases vx (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ ck) (fun i => i.elim0)))))
    have ez := ezD gs
    have law (Y : (atD Ω).Domain) : Formula.satisfies (η.push Y) extendChoice.code.erase ↔
        RatedOn_d (interp ez) (e w) X (e S) Y ∧ Agrees_d (atD Ω) H (e L) Y := by
      have eq : extendChoice.code.erase = extendTest_m :=
        Definitional.ClosedFormula.erase_of_open extendTest_m extendTest_m_freeClosed
      rw [eq]
      exact extendTest_sat_l (interp ez) ez.1 (ZFC.models_zf_l ez) (η.push Y)
    obtain ⟨Y,good⟩ := ok _ gs e chk inj full X src _ vh
    exact (law _).mp (pick Ω gs η vals K vk ⟨Y,(law _).mpr good⟩)
  refine ⟨u,force_rating Z od pr hb top enum onto nu ?_,force_agreement Z od hb top enum onto nt nu ?_⟩
  · intro Ω gs e chk inj full X src K vk
    obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
    obtain_dep ⟨Y,vy⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
    have eq : Y = X := (ezD gs).1.eq_of_same_members _ _ fun y =>
      (rating_domain Z od gs hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nm vy y).trans
        (src y).symm
    exact eq ▸ (out _ gs e chk inj full _ _ _ vy vh vk).1
  intro Ω gs e chk inj full H K vh vk
  obtain_dep ⟨X,vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
  exact (out _ gs e chk inj full _ _ _ vx vh vk).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
