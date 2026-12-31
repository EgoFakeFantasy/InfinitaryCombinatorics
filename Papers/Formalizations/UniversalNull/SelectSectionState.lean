import Formalizations.UniversalNull.SectionTower
import Formalizations.UniversalNull.CheckedRow

/-! Apply the maximum principle once for the entire second state. All eight old parameters are checked together. -/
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

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (st : State_d pairs B S z U)
    (fv : fn V n.val A) (pg : Profile_d pairs w n.val g)
    (read : ∀ i, M.mem i n.val → ∀ v r, ent i v V → ent i r g → Reading_d pairs w T U v r)
    (truth : TruthDigits_d M w D R b t A B T)
    (nt : NamedCharge_d M w D R b A E o t)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open YesMetaZFC.SetTheory.InnerModel
attribute [local simp] ck_force_at_closed_l

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate SectionStep_d / sectionStep_m (u t w A E o C L c X) bound in M using Λ :=
  ⟪charge_sat_l(w,C,L,c,u) ∧ sectionIntegral_sat_l(w,A,E,o,t,X,u)⟫
set_predicate SectionReady_d / sectionReady_m (w A E o C L c X) bound in M using Λ :=
  ⟪∀ t, charge_sat_l(w,A,E,o,t) → ∃ u, charge_sat_l(w,C,L,c,u) ∧ sectionIntegral_sat_l(w,A,E,o,t,X,u)⟫
end

variable (M : Structure.{u}) in
set_predicate SectionAvailable_d / sectionAvailable_m (w A E o C L c X D R b) in M :=
  ⟪checkedRow_sat_l[⟨sectionReady_m,sectionReady_m_freeClosed⟩]
     (rowₛ[w,A,E,o,C,L,c,X],D,R,b)⟫

def sectionChoice : UnarySchema 9 := {code := closedₛ[sectionStep_m_freeClosed] sectionStep_m}

def sectionArgs (M : Structure.{u}) (w A E o C L c X : M.Domain) : Fin 8 → M.Domain :=
  Surface.sp_cons w (Surface.sp_cons A (Surface.sp_cons E (Surface.sp_cons o (Surface.sp_cons C (Surface.sp_cons L (Surface.sp_cons c (Surface.sp_cons X (Fin.elim0))))))))

include hb top nt onto in
theoremₛ choose_section (ready : SectionAvailable_d M w A E o C L c X D R b) :
    ∃ u, NamedCharge_d M w D R b C L c u ∧ SectionView Z ord w b A E o X t u := by
  obtain_dep ⟨row,check,forced⟩ := ready
  let args := sectionArgs M w A E o C L c X
  obtain_dep ⟨ρ,checks,nm⟩ := check_env_l zf hb args
  obtain_dep ⟨u,name,pick⟩ := choose_value Z ord sectionChoice (ρ.push t)
    (Fin.cases nt.1 (fun i => nm (.bound i)))
  have ok : ∀ Γ, ∀ gs : Generic_d M D R D Γ, ∀ e : M.Domain → (atD Γ).Domain, chkD Γ e →
      ∀ a f, valD Γ t a → valD Γ u f →
        SectionStep_d (interp (ezD gs)) f a (e w) (e A) (e E) (e o) (e C) (e L) (e c) (e X) := by
    intro Γ gs e chk a f va vf
    let η : Env (atD Γ) 8 := ⟨e ∘ args,fun _ => a⟩
    obtain_dep ⟨p,gp⟩ := gs.inhabited
    have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
    have pass := (forcing_closed_truth_l zf ord gs sectionReady_m sectionReady_m_freeClosed
      ⟨row,fun _ => D⟩ η (fun i => chk _ _ (check i))).mp ⟨b,gb,forced⟩
    have av : SectionReady_d (interp (ezD gs)) (e w) (e A) (e E) (e o) (e C) (e L) (e c) (e X) :=
      (sectionReady_sat_l (interp (ezD gs)) (ezD gs).1 η).mp pass
    have law (v : (atD Γ).Domain) :
        Formula.satisfies ((η.push a).push v) sectionChoice.code.erase ↔
          SectionStep_d (interp (ezD gs)) v a (e w) (e A) (e E) (e o) (e C) (e L) (e c) (e X) := by
      have eq : sectionChoice.code.erase = sectionStep_m :=
        Definitional.ClosedFormula.erase_of_open sectionStep_m sectionStep_m_freeClosed
      rw [eq]
      exact sectionStep_sat_l (interp (ezD gs)) (ezD gs).1 ((η.push a).push v)
    obtain_dep ⟨v,hv⟩ := av a (read_charge Z ord gs hb top e chk nt va)
    exact (law f).mp (pick Γ gs (η.push a) (Fin.cases va (fun i => chk _ _ (checks i)))
      f vf ⟨v,(law v).mpr hv⟩)
  refine ⟨u,force_charge Z ord hb top enum onto name ?_,?_⟩
  · intro Γ gs e chk _ _ f vf
    obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
    exact (ok Γ gs e chk a f va vf).1
  intro Γ gs e chk _ _ a f va vf
  exact (ok Γ gs e chk a f va vf).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
