import Formalizations.UniversalNull.QuotientRatings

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

def RateView (w b C S f t : M.Domain) : Prop :=
  ∀ Ω, ∀ g : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain,
    (∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)) →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ X, (∀ y, (atD Ω).mem y X ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y) →
    ∀ H, valD Ω t H → RatedOn_d (interp (ezD g)) (e w) X (e S) H

include od gen hb in
theoremₛ rating_domain (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    (dom : ∀ p i, ent p i f → M.mem p C) (nm : FibreName_d M D b f A)
    {X : (atD Ω).Domain} (va : valD Ω A X) (y : (atD Ω).Domain) :
    (atD Ω).mem y X ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y := by
  refine (fibre_value Z od gen hb nm e chk va y).trans ?_
  exact ⟨fun ⟨p,i,pi,gi,eq⟩ => ⟨p,dom _ _ pi,⟨i,pi,gi⟩,eq⟩,
    fun ⟨p,_,⟨i,pi,gi⟩,eq⟩ => ⟨p,i,pi,gi,eq⟩⟩

include hb top in
theoremₛ read_rating (nr : NamedRate_d M w D V b C S f t) : RateView Z od w b C S f t := by
  obtain_dep ⟨_,dom,A,s,k,nm,cs,ck,force⟩ := nr
  intro Ω gs e chk _ _ X src H vh
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  obtain_dep ⟨Y,va⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
  have ez := ezD gs
  have eq : Y = X := ez.1.eq_of_same_members _ _ fun y =>
    (rating_domain Z od gs hb e chk dom nm va y).trans (src y).symm
  subst Y
  let ρ : Env M 4 := ⟨Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons s (Surface.sp_cons k (Fin.elim0)))),fun _ => D⟩
  let η : Env (atD Ω) 4 := ⟨Surface.sp_cons H (Surface.sp_cons X (Surface.sp_cons (e S) (Surface.sp_cons (e w) (Fin.elim0)))),fun _ => X⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vh (Fin.cases va (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ ck) (fun i => i.elim0))))
  have ok := (forcing_closed_truth_l zf od gs rateTest_m rateTest_m_freeClosed ρ η vals).mp
    ⟨b,gb,force b hb (gs.proper _ gb).2⟩
  exact (rateTest_sat_l (interp ez) ez.1 (ZFC.models_zf_l ez) η).mp ok

include pr hb top in
theoremₛ force_rating (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nt : Name_d M D t) (view : RateView Z od w b C S f t) : NamedRate_d M w D V b C S f t := by
  obtain_dep ⟨A,nm⟩ := fibre_name Z pr hb
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  have dom p i (pi : ent p i f) := pr.1.input_mem_of_pairMember pi
  refine ⟨nt,dom,A,s,k,nm,cs,ck,?_⟩
  let ρ : Env M 4 := ⟨Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons s (Surface.sp_cons k (Fin.elim0)))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nt (Fin.cases nm.1 (Fin.cases ns (Fin.cases nk (fun i => i.elim0))))
  intro p hp nz
  apply forces_countable_l od zf enum onto rateTest_m rateTest_m_freeClosed ρ names hp nz
  intro Ω gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  have ez := ezD gs
  apply (rateTest_sat_l (interp ez) ez.1 (ZFC.models_zf_l ez) η).mpr
  change RatedOn_d (interp ez) (η.bound 3) (η.bound 1) (η.bound 2) (η.bound 0)
  have ew : η.bound 3 = e w := qval_unique_l (val 3) (chk _ _ ck)
  have es : η.bound 2 = e S := qval_unique_l (val 2) (chk _ _ cs)
  rw [ew,es]
  exact view _ gs e chk inj full _ (rating_domain Z od gs hb e chk dom nm (val 1)) _ (val 0)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
