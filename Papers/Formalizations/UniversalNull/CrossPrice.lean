import Formalizations.UniversalNull.PayoffTable
import Formalizations.UniversalNull.NamedCharge
import Formalizations.UniversalNull.BoxArrow

/-! Equality of the two prices at possibly different events and in different algebras. -/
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

variable (M)
set_predicate CrossTest_d / crossTest_m (t v x y) bound in M :=
  ⟪∀ r s, entry_sat_l(x,r,t) → entry_sat_l(y,s,v) → valueEq_sat_l(r,s)⟫

set_predicate CrossPrice_d / crossPrice_m (D R b t v x y) in M :=
  ⟪∃ a c, check_sat_l(b,x,a) ∧ check_sat_l(b,y,c) ∧
    force_all_anchor_sat_l[⟨crossTest_m,crossTest_m_freeClosed⟩] (rowₛ[t,v,a,c],D,R,D)⟫

variable {M}

def CrossAgreement (b t v x y : M.Domain) : Prop :=
  ∀ Γ, Generic_d M D R D Γ → ∀ e : M.Domain → (atD Γ).Domain, chkD Γ e →
    Function.Injective e → (∀ x y, (atD Γ).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ H K, valD Γ t H → valD Γ v K → CrossTest_d (atD Γ) H K (e x) (e y)

include ord hb top onto in
theoremₛ cross_price (tn : Name_d M D t) (vn : Name_d M D v) :
    CrossPrice_d M D R b t v x y ↔ CrossAgreement Z (D := D) (R := R) b t v x y := by
  constructor
  · rintro ⟨a,c,ca,cc,law⟩ Γ gs e chk _ _ H K vh vk
    obtain_dep ⟨p,gp⟩ := gs.inhabited
    have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
    let ρ : Env M 4 := ⟨Surface.sp_cons t (Surface.sp_cons v (Surface.sp_cons a
      (Surface.sp_cons c (Fin.elim0)))),fun _ => D⟩
    let η : Env (atD Γ) 4 := ⟨Surface.sp_cons H (Surface.sp_cons K (Surface.sp_cons (e x)
      (Surface.sp_cons (e y) (Fin.elim0)))),fun _ => H⟩
    have vals : ∀ i, valD Γ (ρ.bound i) (η.bound i) :=
      Fin.cases vh (Fin.cases vk (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ cc) (fun i => i.elim0))))
    exact (crossTest_sat_l (atD Γ) (ezD gs).1 η).mp
      ((forcing_closed_truth_l zf ord gs crossTest_m crossTest_m_freeClosed ρ η vals).mp
        ⟨b,gb,law _ hb (gs.proper _ gb).2⟩)
  intro same
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb x
  obtain_dep ⟨c,cc,nc,_⟩ := zf_check_l M zf hb y
  refine ⟨a,c,ca,cc,?_⟩
  let ρ : Env M 4 := ⟨Surface.sp_cons t (Surface.sp_cons v (Surface.sp_cons a
    (Surface.sp_cons c (Fin.elim0)))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases tn (Fin.cases vn (Fin.cases na (Fin.cases nc (fun i => i.elim0))))
  intro p hp ne
  apply forces_countable_l ord zf enum onto crossTest_m crossTest_m_freeClosed ρ names hp ne
  intro Γ gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ hp))
  apply (crossTest_sat_l (atD Γ) (ezD gs).1 η).mpr
  change CrossTest_d (atD Γ) (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3)
  have ex : η.bound 2 = e x := qval_unique_l (val 2) (chk _ _ ca)
  have ey : η.bound 3 = e y := qval_unique_l (val 3) (chk _ _ cc)
  rw [ex,ey]
  exact same Γ gs e chk inj full _ _ (val 0) (val 1)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
