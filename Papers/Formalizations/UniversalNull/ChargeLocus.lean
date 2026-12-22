import Formalizations.UniversalNull.ChargeKernel

/-! Ultrafilters separating the common support from its complement. The single filter H contains the complements of all events missed by the family. -/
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
open Forest Insertion Samples
open Samples.Pricing Birth Samples.Average Samples.Mesh
variable (alg : BooleanZF.Boolean_d pairs A R z) (locus : Locus_d pairs A R z U Q)
    (ch : Charge_d pairs w A R z f)
    (live : ∀ x r, ent x r f → NonzeroValue_d M r → M.mem x Q)
variable (res : Restricted_d M Q R V) (oq : Cond_order_d M Q V Q)
    (reg : Regular_d M Q V C S o) (big : BooleanZF.Cba_d pairs C S o)
variable (family : Detecting_d pairs w A R z Q T)

include hw alg family

theoremₛ detecting_locus : ∃ U, Locus_d pairs A R z U Q := by
  obtainₛ U,cut := ⟪W ∈ 𝒫(A) | state_sat_l(A,R,z,W) ∧ W ⊆ Q⟫ using pairs
  refine ⟨U,fun _ h => ((cut _).mp h).2.1,?_⟩
  intro x
  refine ⟨?_,fun ⟨W,wu,xw⟩ => ((cut _).mp wu).2.2 x xw⟩
  intro hx
  obtainₛ H,good := ⟪y ∈ A | ∀ a ∈ Q, ∃ d ∈ Q, entry_sat_l(d,a,R) ∧ entry_sat_l(d,y,R)⟫
  have sub a (ha : M.mem a Q) := (detected_member Z family ha).1
  have nz a (ha : M.mem a Q) := (detected_member Z family ha).2
  have meet y (hy : M.mem y H) a (ha : M.mem a Q) := ((good _).mp hy).2 _ ha
  have base : Base_d M A R z H := by
    refine ⟨fun _ h => ((good _).mp h).1,?_,?_,?_⟩
    · intro hz
      obtain_dep ⟨d,hd,_,dz⟩ := meet _ hz _ hx
      exact nz _ hd (alg.order.antisymm _ _ (sub _ hd) alg.bot_mem dz (alg.bot_le _ (sub _ hd)))
    · obtain_dep ⟨t,imp⟩ := alg.imp _ _ alg.bot_mem alg.bot_mem
      refine ⟨t,(good _).mpr ⟨imp.1,?_⟩⟩
      intro a ha
      exact ⟨a,ha,alg.order.refl _ (sub _ ha),(imp.2 _ (sub _ ha)).mpr
        (fun _ h => (BooleanZF.meet_bounds_d pairs alg.order h).2)⟩
    intro y hy v hv
    have ya := ((good _).mp hy).1
    have va := ((good _).mp hv).1
    obtain_dep ⟨d,md⟩ := alg.meet _ _ ya va
    refine ⟨d,(good _).mpr ⟨md.1,?_⟩,BooleanZF.meet_bounds_d pairs alg.order md⟩
    intro a ha
    obtain_dep ⟨p,hp,pa,py⟩ := meet y hy a ha
    obtain_dep ⟨q,hq,qp,qv⟩ := meet v hv p hp
    exact ⟨q,hq,alg.order.trans _ _ _ (sub _ hq) (sub _ hp) (sub _ ha) qp pa,
      (md.2 _ (sub _ hq)).mpr ⟨alg.order.trans _ _ _ (sub _ hq) (sub _ hp) ya qp py,qv⟩⟩
  obtainₛ F,one := ⟪{x}⟫
  have xa := sub _ hx
  have fx : Base_d M A R z F :=
    ⟨fun a ha => ((one _).mp ha).symm ▸ xa,fun h => nz _ hx ((one _).mp h).symm,
      ⟨x,(one _).mpr rfl⟩,fun _ h _ k => ⟨x,(one _).mpr rfl,
        ((one _).mp h).symm ▸ alg.order.refl _ xa,((one _).mp k).symm ▸ alg.order.refl _ xa⟩⟩
  obtain_dep ⟨W,st,fw,hw'⟩ := joint_in_model Z w A R z F H hw ((boolean_iff Z).mpr alg).1 fx base (by
    intro a ha y hy d m
    obtain rfl := (one _).mp ha
    obtain_dep ⟨p,hp,le⟩ := meet _ hy _ hx
    intro e
    exact nz _ hp (alg.order.antisymm _ _ (sub _ hp) alg.bot_mem
      (e ▸ (m.2 _ (sub _ hp)).mpr le) (alg.bot_le _ (sub _ hp))))
  refine ⟨W,(cut _).mpr ⟨st.1.1,st,?_⟩,fw _ ((one _).mpr rfl)⟩
  intro y yw
  have ya := st.1.1 _ yw
  obtain_dep ⟨n,neg⟩ := alg.imp _ _ ya alg.bot_mem
  apply Classical.byContradiction
  intro no
  apply (st.2.2.2 _ ya _ neg).mp _ yw
  apply hw' _ ((good _).mpr ⟨neg.1,?_⟩)
  intro a ha
  obtain_dep ⟨d,m⟩ := alg.meet _ _ (sub _ ha) neg.1
  exact ⟨d,detected_avoid Z hw alg family ha ya no neg m,BooleanZF.meet_bounds_d pairs alg.order m⟩

include res oq in
theoremₛ price_support : OrderPrice_d pairs w Q V := by
  obtain_dep ⟨_,l⟩ := detecting_locus Z hw alg family
  exact detecting_order Z hw alg l res oq family

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
