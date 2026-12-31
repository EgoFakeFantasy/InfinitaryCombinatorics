import Formalizations.UniversalNull.RelationName
import Formalizations.UniversalNull.NameChoice
import Formalizations.UniversalNull.RateAgreement
import Formalizations.UniversalNull.ReadRating

/-! Choose one name agreeing with every earlier state simultaneously. A single distinguished predecessor would not suffice at intermediate limits. -/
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
open Samples
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate JointRateTest_d / jointRateTest_m (K G X S w) bound in M using I₀ :=
  ⟪ratedOn_sat_l(w,X,S,K) ∧ ∀ I H, entry_sat_l(I,H,G) → agrees_sat_l(H,I,K)⟫

def jointRateChoice : UnarySchema 4 := {code := closedₛ[jointRateTest_m_freeClosed] jointRateTest_m}

def CanPriceFamily (w b C S f F : M.Domain) : Prop :=
  ∀ Ω, ∀ g : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain,
    chkD Ω e → Function.Injective e →
    (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ X, (∀ y, (atD Ω).mem y X ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y) →
    ∀ G, (∀ i H, Entry_d (atD Ω) i H G ↔ ∃ I v, ent I v F ∧ e I = i ∧ valD Ω v H) →
    ∃ K, RatedOn_d (interp (ezD g)) (e w) X (e S) K ∧
      ∀ I H, Entry_d (atD Ω) I H G → Agrees_d (atD Ω) H I K

include pr hb top in
theoremₛ choose_family (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (namesF : ∀ I v, ent I v F → Name_d M D v) (ok : CanPriceFamily Z od w b C S f F) :
    ∃ u, NamedRate_d M w D V b C S f u ∧ ∀ I v, ent I v F → NamedAgreement_d M D V b v I u := by
  obtain_dep ⟨t,nt,read⟩ := relation_name Z od hb namesF
  obtain_dep ⟨A,nm⟩ := fibre_name Z pr hb
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  let ρ : Env M 4 := ⟨Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons s (Surface.sp_cons k (Fin.elim0)))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nt (Fin.cases nm.1 (Fin.cases ns (Fin.cases nk (fun i => i.elim0))))
  obtain_dep ⟨u,nu,pick⟩ := choose_value Z od jointRateChoice ρ names
  have out (Ω) (gs : Generic_d M D V D Ω) (e : M.Domain → (atD Ω).Domain)
      (chk : chkD Ω e) (inj : Function.Injective e)
      (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
      (X H K) (vx : valD Ω A X) (vh : valD Ω t H) (vk : valD Ω u K) :
      RatedOn_d (interp (ezD gs)) (e w) X (e S) K ∧ (∀ I W, Entry_d (atD Ω) I W H → Agrees_d (atD Ω) W I K) := by
    have src := rating_domain Z od gs hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nm vx
    let η : Env (atD Ω) 4 := ⟨Surface.sp_cons H (Surface.sp_cons X (Surface.sp_cons (e S) (Surface.sp_cons (e w) (Fin.elim0)))),fun _ => X⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
      Fin.cases vh (Fin.cases vx (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ ck) (fun i => i.elim0))))
    have ez := ezD gs
    have law (Y : (atD Ω).Domain) : Formula.satisfies (η.push Y) jointRateChoice.code.erase ↔
        RatedOn_d (interp ez) (e w) X (e S) Y ∧ (∀ I W, Entry_d (atD Ω) I W H → Agrees_d (atD Ω) W I Y) := by
      have eq : jointRateChoice.code.erase = jointRateTest_m :=
        Definitional.ClosedFormula.erase_of_open jointRateTest_m jointRateTest_m_freeClosed
      rw [eq]
      exact jointRateTest_sat_l (interp ez) ez.1 (ZFC.models_zf_l ez) (η.push Y)
    obtain ⟨Y,good⟩ := ok _ gs e chk inj full X src _ (read _ gs e chk _ vh)
    exact (law _).mp (pick Ω gs η vals K vk ⟨Y,(law _).mpr good⟩)
  refine ⟨u,force_rating Z od pr hb top enum onto nu ?_,?_⟩
  · intro Ω gs e chk inj full X src K vk
    obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
    obtain_dep ⟨Y,vy⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
    have eq : Y = X := (ezD gs).1.eq_of_same_members _ _ fun y =>
      (rating_domain Z od gs hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nm vy y).trans
        (src y).symm
    exact eq ▸ (out _ gs e chk inj full _ _ _ vy vh vk).1
  intro I v iv
  apply force_agreement Z od hb top enum onto (namesF _ _ iv) nu
  intro Ω gs e chk inj full W K vw vk
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
  obtain_dep ⟨X,vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
  exact (out _ gs e chk inj full _ _ _ vx vh vk).2 _ _ ((read _ gs e chk _ vh _ _).mpr ⟨I,v,iv,rfl,vw⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
