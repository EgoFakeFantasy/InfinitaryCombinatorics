import Formalizations.UniversalNull.OneVoter
import Formalizations.UniversalNull.CellName
import Formalizations.UniversalNull.CheckedPrice

/-! Each charge in a particular extension is read from an everywhere valid charge name. Use a point mass off the event that the original name denotes a charge. -/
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
open Forest Insertion Samples.Disintegration RandomInput
variable {θ χ Λ Δ Ψ Φ φ ε : M.Domain}
variable (alg : Cba_d pairs B S z)
    (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b C L c u)
variable (pan : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (st : State_d pairs B S z U)
    (one : ∀ a, M.mem a J → ent a U F)
    (hj : M.mem j J)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)

variable (L₀ : kpair_convention_l.Interpretation M) in
set_predicate SelectCharge_d / selectCharge_m (u t w B S z) bound in M using L₀ :=
  ⟪charge_sat_l(w,B,S,z,u) ∧
    (charge_sat_l(w,B,S,z,t) → Formula.satisfies_extensionalEq_iff_eq(u,t))⟫

include hw alg ord onto hb top in
theoremₛ realize_charge (nonempty : ∃ x, M.mem x B ∧ x ≠ z)
    {Γ : M.Domain → Prop} (gs : Generic_d M D R D Γ)
    (e : M.Domain → (atD Γ).Domain) (chk : chkD Γ e)
    {v : (atD Γ).Domain}
    (cost : Charge_d (interp (ezD gs)) (e w) (e B) (e S) (e z) v) :
    ∃ t, NamedCharge_d M w D R b B S z t ∧ valD Γ t v := by
  obtain_dep ⟨a,ha,nz⟩ := nonempty
  obtain_dep ⟨U,st,_⟩ := state_through Z hw ((boolean_iff Z).mpr alg.toBoolean_d).1 ha nz
  obtain_dep ⟨d,point⟩ := point_charge Z hw alg.toBoolean_d st
  obtain_dep ⟨t,tn,tv⟩ := value_name_l v
  let args : Fin 4 → M.Domain := Surface.sp_cons w (Surface.sp_cons B (Surface.sp_cons S (Surface.sp_cons z (Fin.elim0))))
  obtain_dep ⟨u,nu,pick⟩ := pick_over_name Z ord hb selectCharge_m selectCharge_m_freeClosed args tn
  have law : ∀ Ω, ∀ g : Generic_d M D R D Ω, ∀ j : M.Domain → (atD Ω).Domain,
      chkD Ω j → ∀ a b, valD Ω t a → valD Ω u b →
      (∃ y, SelectCharge_d (interp (ezD g)) y a (j w) (j B) (j S) (j z)) →
      SelectCharge_d (interp (ezD g)) b a (j w) (j B) (j S) (j z) := by
    intro Ω g j cj a b va vb h
    let η : Env (atD Ω) 5 := ⟨Surface.sp_cons a (j ∘ args),fun _ => a⟩
    have eq y := selectCharge_sat_l (interp (ezD g)) (ezD g).1 (η.push y)
    obtain_dep ⟨y,hy⟩ := h
    exact (eq b).mp (pick Ω g j cj a b va vb η rfl ⟨y,(eq y).mpr hy⟩)
  refine ⟨u,force_charge Z ord hb top enum onto nu ?_,?_⟩
  · intro Ω g j cj inj full b vb
    obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := D) (U := Ω) tn
    apply (law _ g j cj a b va vb ?_).1
    by_cases h : Charge_d (interp (ezD g)) (j w) (j B) (j S) (j z) a
    · exact ⟨a,h,fun _ => rfl⟩
    exact ⟨j d,transfer_charge Z (ezD g) j inj full hw point.1,fun p => (h p).elim⟩
  obtain_dep ⟨b,vb⟩ := name_value_l (R := R) (z := D) (U := Γ) nu
  exact (law _ gs e chk v b tv vb ⟨v,cost,fun _ => rfl⟩).2 cost ▸ vb

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
