import Formalizations.UniversalNull.DirectedSections
import Formalizations.UniversalNull.ActualLive
import Formalizations.UniversalNull.PayCharge
import Formalizations.UniversalNull.PriceAgreement
import Formalizations.UniversalNull.TruthDigits

/-! The actual table is the truth table of a single named probability on old events, continuous on every old directed family. -/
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

open RandomInput YesMetaZFC.SetTheory.InnerModel
variable {Ψ Φ : M.Domain}
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include stage hw py table onto in
theoremₛ actual_charge :
    ∃ a, NamedCharge_d M w B R b D V z a ∧ TruthDigits_d M w B R b a D K X ∧
      ContinuousName Z stage.1 w b D V a := by
  obtain_dep ⟨u,_,Y,act,_,_,graph,tab⟩ := table
  have st := stage
  obtain_dep ⟨ord,hb,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,_⟩ := st
  obtain_dep ⟨a,na,code⟩ := named_pay_charge Z ord enum onto hb top
    (w := w) (A := D) (E := V) (o := z) act.1 (by
      intro Ω gen e chk inj all v vu
      obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
      obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
      obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
      obtain_dep ⟨Γ,_,law⟩ := (read_actual_view Z ord step reg gen va vt e inj all chk vp act vu).1
      exact ⟨e F,Γ,law⟩)
  have digits : StateDigits Z ord b a w D X := by
    intro Ω gen
    obtain_dep ⟨p,gp⟩ := gen.inhabited
    have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
    obtain_dep ⟨e,ce,ef,ei⟩ := check_map_l ord zf gen gb
    obtain_dep ⟨v,vu⟩ := name_value_l (R := R) (z := B) (U := Ω) act.1
    obtain_dep ⟨h,ah⟩ := name_value_l (R := R) (z := B) (U := Ω) na.1
    exact ⟨e,h,v,ce,ei,ef,ah,code Ω gen e ce ei ef v h vu ah,
      graph_reads_at Z ord gen e ei ef ce gb graph vu⟩
  refine ⟨a,na,force_digits Z ord hb top enum onto tab digits na,?_⟩
  intro Ω gen e chk inj all h ah
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  have nz := preserves_zfc_l ord Z gen
  have nat := (checked_law Z nz e inj all hw py).1
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨v,vu⟩ := name_value_l (R := R) (z := B) (U := Ω) act.1
  have random := Prefix.read_full_random Z ord gen e hw py names inj all step.base gb va vt vp
  have dec := code Ω gen e chk inj all v h vu ah
  obtain_dep ⟨⟨Γ,tr,_⟩,K',H',z',g',ro,ba,data,fib⟩ :=
    read_actual_data Z ord step reg gen va vt e inj all chk vp act vu
  intro I sub dir x sup r t xr ht bound
  obtain_dep ⟨X',_,sx,pay⟩ := fib x sup.1
  obtain_dep ⟨J,jk,rising,js,image⟩ := directed_sections Z ord step big reg gen va vt gb
    random.2.2.1 e chk inj all ro tr sub dir sup sx
  have Xr := (pay _).mp ((dec _ ((image_member_l e inj all).mpr sup.1) _).mpr xr)
  refine Laws.charge_continuous nz nat ba data.1 data.2.1 jk js rising Xr ht ?_
  intro y hy
  obtain_dep ⟨d,hd,dy⟩ := (image y).mp hy
  obtain_dep ⟨s,ds,le⟩ := bound d hd
  obtain_dep ⟨Y',_,sy,price⟩ := fib d (sub _ hd)
  have eq : y = Y' := nz.1.eq_of_same_members _ _ (fun q => (dy q).trans (sy q).symm)
  subst y
  exact ⟨s,(price _).mp ((dec _ ((image_member_l e inj all).mpr (sub _ hd)) _).mpr ds),le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
