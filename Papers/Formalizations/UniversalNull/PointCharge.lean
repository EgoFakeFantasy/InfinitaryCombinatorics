import Formalizations.UniversalNull.WeakLimit
import Formalizations.UniversalNull.SampleMixture

/-! A constant panel turns a two-valued Boolean state into a charge with exact digits at every internal precision. -/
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

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate PointCharge_d / pointCharge_m (t Γ w B S z) bound in M using J₀ :=
  ⟪charge_sat_l(w,B,S,z,t) ∧
    (∀ x ∈ B, (∃ r, entry_sat_l(x,r,t) ∧ nonzeroValue_sat_l(r)) ↔ x ∈ Γ) ∧
    ∀ x r n k, entry_sat_l(x,r,t) → entry_sat_l(n,k,r) →
      (x ∈ Γ → Formula.satisfies_extensionalEq_iff_eq(k,n)) ∧
      (x ∉ Γ → Formula.satisfies_isEmpty_iff(k))⟫

include hw in
theoremₛ point_charge (alg : Boolean_d pairs B S z) (st : State_d pairs B S z Γ) :
    ∃ t, PointCharge_d pairs t Γ w B S z := by
  obtainₛ J,pj := ⟪𝒫(w)⟫
  obtain_dep ⟨I,L,tr,_⟩ := cube_trials Z hw pj
  obtain_dep ⟨H,ultra,_⟩ := FilterZF.uf_extend_l Z hw tr.2.1 tr.2.2
  have trials : Trials_d pairs w J I H := ⟨tr.1,ultra.1,ultra.2.1⟩
  obtainₛ Q,pq := ⟪𝒫(B)⟫
  have hΓ := (pq Γ).mpr st.1.1
  obtainₛ F,ff,read := ⟪j ∈ J ↦ U ∈ Q | U = Γ⟫ using pairs
  have pan : Panel_d pairs B S z J F :=
    ⟨Q,pq,ff,fun j U ju => ((read _ _).mp ju).2.symm ▸ st⟩
  obtain_dep ⟨t,ch,lim,full⟩ := panel_charge Z hw alg pan trials ultra
  obtain_dep ⟨_,_,ft⟩ := ch.1
  obtain_dep ⟨s,_,zs⟩ := ft.2.2 z alg.bot_mem
  have votes j (hj : M.mem j J) x : Vote_d M F x j ↔ M.mem x Γ := by
    exact ⟨fun ⟨U,ju,hx⟩ => ((read j U).mp ju).2 ▸ hx,
      fun hx => ⟨Γ,(read _ _).mpr ⟨hj,rfl⟩,hx⟩⟩
  have digits x r n k (xr : ent x r t) (nk : ent n k r) :
      (M.mem x Γ → k = n) ∧ (¬ M.mem x Γ → ∀ i, ¬ M.mem i k) := by
    refine ⟨fun yes => full x r xr (fun j hj => (votes _ hj x).mpr yes) n k nk,?_⟩
    intro no
    have eq := same_limit Z hw trials ultra (lim _ _ xr) (lim _ _ zs) (by
      intro j hj
      rw [votes j hj x,votes j hj z]
      exact ⟨fun h => (no h).elim,fun h => (st.1.2.1 h).elim⟩)
    exact (ch.2.1 _ _ zs).2.1 rfl _ _ (eq ▸ nk)
  refine ⟨t,ch,?_,digits⟩
  intro x hx
  constructor
  · rintro ⟨r,xr,n,k,nk,i,hi⟩
    exact Classical.byContradiction fun no => (digits _ _ _ _ xr nk).2 no i hi
  intro yes
  obtain_dep ⟨a,_,ha⟩ := hw.1.1
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 a ha
  obtain_dep ⟨r,_,xr⟩ := ft.2.2 x hx
  obtain_dep ⟨k,_,nk⟩ := (ch.2.1 _ _ xr).1.1.2.2 n hn
  have e := (digits _ _ _ _ xr nk).1 yes
  subst k
  exact ⟨r,xr,n,n,nk,a,(sn a).mpr (.inr fun _ => Iff.rfl)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
