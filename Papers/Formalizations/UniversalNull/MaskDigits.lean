import Formalizations.UniversalNull.ActualCharge
import Formalizations.UniversalNull.SectionPrices

/-! Masking by a base event keeps the exact digit on its positive side, because both read the same section in one actual table. -/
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
variable {Ω' : M.Domain → Prop}

include stage table in
theoremₛ mask_digits (hx : M.mem x D) (yy : ent Y y F) (meet : Meet_d pairs D V x y d)
    (hm : M.mem m w) (hl : M.mem l w) (mark : Mark_d M X d m l L)
    (gen : Generic_d M B R B Ω') (seen : ∃ p, Ω' p ∧ M.mem p L) :
    ((∃ p, Ω' p ∧ M.mem p Y) → ∃ U, M.mem U K ∧ Mark_d M X x m l U ∧ ∃ p, Ω' p ∧ M.mem p U) ∧
    (¬ (∃ p, Ω' p ∧ M.mem p Y) → ∀ i, ¬ M.mem i l) := by
  obtain_dep ⟨u,_,_,nu,_,_,graph,tab⟩ := table
  obtain_dep ⟨ord,hb,top,base,_,names,_,step,big,_,_,_,_,pr,coord,reg,alg,emb,_⟩ := stage
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gen gb
  have nz := preserves_zfc_l ord Z gen
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω') names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω') names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω') names.2.2.1
  obtain_dep ⟨v,vu⟩ := name_value_l (R := R) (z := B) (U := Ω') nu.1
  obtain_dep ⟨_,K',H',z',g',ro,_,data,read⟩ :=
    read_actual_data Z ord step reg gen va vt e inj all chk vp nu vu
  obtain_dep ⟨d',hd,sd,pd⟩ := read d meet.1
  obtain_dep ⟨x',_,sx,px⟩ := read x hx
  obtain_dep ⟨r,_,dr⟩ := data.1.1.choose_spec.2.2.2 _ hd
  have truth := graph_reads_at Z (w := w) (D := D) ord gen e inj all chk gb graph vu
  have ml := (truth d meet.1 r ((pd _).mpr dr) m hm l hl L mark).mp seen
  have both := section_mask Z ord step big reg alg pr coord base emb gen va vt gb hx yy meet
  constructor
  · intro yes
    have eq : d' = x' := nz.1.eq_of_same_members _ _ fun s =>
      (sd s).trans ((both s).trans (Iff.trans ⟨And.left,fun h => ⟨h,yes⟩⟩ (sx s).symm))
    obtain_dep ⟨U,uk,mk,_⟩ := tab _ hx _ hm _ hl
    exact ⟨U,uk,mk,(truth x hx r ((px _).mpr (eq ▸ dr)) m hm l hl U mk).mpr ml⟩
  intro no i hi
  have empty : d' = z' := nz.1.eq_of_same_members _ _ fun s =>
    ⟨fun h => (no (((both s).mp ((sd s).mp h)).2)).elim,fun h => (ro.2.1 _ h).elim⟩
  exact (data.1.2.1 _ _ dr).2.1 empty _ _ ml _ ((image_member_l e inj all).mpr hi)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
