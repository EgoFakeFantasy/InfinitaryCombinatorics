import Formalizations.UniversalNull.MaskSupport
import Formalizations.UniversalNull.CheckedBoolean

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
open Samples.Disintegration Samples.Average Birth Samples.Mesh RandomInput
variable (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (src : BooleanZF.Boolean_d pairs A R z) (masks : BooleanZF.Boolean_d pairs I J z)
    (qi : Inclusion_d pairs I J z A R z q) (ri : Inclusion_d pairs I J z B S z ρ)
    (input : ReopenedInput_d pairs w X Y z σ T D V b B S A R F q ρ g f u)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {W' W'' : M.Domain}

include Z od hb top reg alg src masks qi ri input onto hw gen in
theoremₛ masked_reading (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    {v r s : (atD Ω).Domain} (vu : valD Ω u v)
    (hx : M.mem x A) (ay : ent a y q) (aw : ent a W ρ)
    (m : BooleanZF.Meet_d pairs A R x y d)
    (xr : Entry_d (atD Ω) (e x) r v) (ds : Entry_d (atD Ω) (e d) s v) :
    ((∃ p, Ω p ∧ M.mem p W) → ValueEq_d (atD Ω) r s) ∧
    (¬(∃ p, Ω p ∧ M.mem p W) → ¬ NonzeroValue_d (atD Ω) s) := by
  have hits {a y d W} (ay : ent a y q) (aw : ent a W ρ)
      (m : BooleanZF.Meet_d pairs A R x y d)
      (h : ChargeHit_d (atD Ω) v (e d)) : ∃ p, Ω p ∧ M.mem p W := by
    obtain_dep ⟨p,gp,pos⟩ := (charge_hit_truth Z od gen hb e chk d vu).mpr h
    exact ⟨p,gp,mask_support_at Z od hb top reg alg src masks qi ri input enum onto ay aw m.1
      (BooleanZF.meet_bounds_d pairs src.order m).2 (gen.proper _ gp).1 pos⟩
  refine ⟨?_,fun no pos => no (hits ay aw m ⟨s,ds,pos⟩)⟩
  rintro ⟨l,gl,lW⟩
  have ha := qi.1.1.input_mem_of_pairMember ay
  have hy := qi.1.1.output_mem_of_pairMember ay
  have hW := ri.1.1.output_mem_of_pairMember aw
  obtain_dep ⟨a',na⟩ := masks.imp _ _ ha masks.bot_mem
  obtain_dep ⟨y',_,ay'⟩ := qi.1.1.2.2 _ na.1
  obtain_dep ⟨W',_,aw'⟩ := ri.1.1.2.2 _ na.1
  have ny := qi.2.2.2 _ _ _ _ ay ay' na
  have nW := ri.2.2.2 _ _ _ _ aw aw' na
  obtain_dep ⟨d',m'⟩ := src.meet _ _ hx ny.1
  have ez := ezD gen
  have ch := read_charge Z od gen hb top e chk input.2.2.1 vu
  obtain_dep ⟨t,_,dt⟩ := ch.1.choose_spec.2.2.2 _ ((image_member_l e inj full).mpr m'.1)
  have zero : ¬NonzeroValue_d (atD Ω) t := by
    intro pos
    obtain_dep ⟨p,gp,pn⟩ := hits ay' aw' m' ⟨t,dt,pos⟩
    have anti := (ropen_neg_values_l zf od reg.1 reg.2.2 alg.toBoolean_d reg.2.1 hW nW p).mp pn
    obtain_dep ⟨t,gt,tp,tl⟩ := gen.directed _ _ gp gl
    have ht := gen.proper _ gt
    exact anti.2.2 t ⟨ht.1,ht.2,tp⟩
      (((reg.1 W).mp hW).2.1 l t (gen.proper _ gl).1 ⟨ht.1,ht.2,tl⟩ lW)
  obtain ⟨dis,join⟩ := divide_event Z hw src hx hy ny m m'
  have sm := ch.2.2 _ _ _ _ _ _ ds dt xr (Birth.checked_meet Z ez e inj full dis)
    (transfer_join Z ez e inj full join)
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have fa := (boolean_iff ez).mp (checked_boolean Z ez e inj full src)
  exact ⟨Laws.add_null ez nat (ch.2.1 _ _ ds).1 (ch.2.1 _ _ dt).1 (ch.2.1 _ _ xr).1 sm zero,
    weak_mono ez nat fa ch ds xr ((image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp
      (BooleanZF.meet_bounds_d pairs src.order m).1)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
