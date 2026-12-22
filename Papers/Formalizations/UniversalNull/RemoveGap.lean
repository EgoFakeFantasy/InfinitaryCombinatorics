import Formalizations.UniversalNull.MarkFloor
import Formalizations.UniversalNull.FillHalf
import Formalizations.UniversalNull.ClopenSections
import Formalizations.UniversalNull.PrincipalSections

/-! An arbitrary section covered after restriction to a clopen is covered on the whole space at the cost of the omitted clopen. All the calculations take place in the base forcing extension. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
open BooleanZF
variable {χ : M.Domain} (change : InputChange_d pairs P D V z Φ Ψ g r χ)
open Samples Samples.Mesh Samples.Average Birth
variable (actual : ActualTable_d zf w B R b W t A T D F z V K Q X₀)
local_alias "meetMark" => fun I => ∃ p, Ω p ∧ M.mem p I


open Prefix Support
include hw py ord gen va vt gb stage vp chk inj all onto nat random in
theoremₛ remove_gap (hx : M.mem X D) (cu : Clopen_d M w P U) (ne : ∃ x, M.mem x U)
    (ui : ent U i Ψ) (m : Meet_d pairs D V X i Y)
    (outside : ∀ x, M.mem x L ↔ M.mem x P ∧ ¬ M.mem x U)
    (hj : M.mem j w) (nj : M.mem n j) (tiny : Tiny_d pairs w j L)
    (err : Error_d tar (ι w) P' (ι j) O')
    (bound : ∀ s, hit Y s → Almost_d tar (ι w) P' s O') :
    ∃ E, Error_d tar (ι w) P' (ι n) E ∧ ∀ s, hit X s → Almost_d tar (ι w) P' s E := by
  have zz := ez
  have zext := ZFC.models_zf_l zz
  have power := random.2.1.1
  have law := checked_law Z ez ι inj all hw py
  obtain_dep ⟨U',exp,cl,tr,_⟩ := (law.2 P' power).2 (ι U) (check_clopen ι inj all cu)
  obtainₛ L',outside' := ⟪x ∈ P' | x ∉ U'⟫
  have ct := clopen_diff ez nat (CantorMass.full nat P') cl outside'
  have cmp x (hp : M.mem x P) : (Ext).mem (ι x) L' ↔ M.mem x L := by
    have hp' := (mem').mpr hp
    rw [outside',outside,tr _ hp',image_member_l ι inj all,and_iff_right hp,
      and_iff_right ((law.2 P' power).1.1 _ hp')]
  have small := (check_tiny Z ez ι inj all hw nat py
    (fun _ h => ((outside _).mp h).1) cmp hj).mpr tiny
  obtain_dep ⟨E',ee,un⟩ := error_add ez nat power ((mem').mpr hj) ((mem').mpr nj) err
    ⟨open_of_clopen ct,light ez P' small⟩
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,alg,_,_,cm,_⟩ := st
  refine ⟨E',ee,?_⟩
  intro s sx
  have hs := Prefix.fiber_member Z ord step reg gen va gb hx sx
  have ms := ((random.1 _).mp hs).1
  obtainₛ v,meet := ⟪x ∈ s | x ∈ U'⟫
  have mv := measurable_inter ez nat power ms (meas_open ez nat power (open_of_clopen cl)) meet
  have sv : Almost_d tar (ι w) P' v O' := by
    by_cases no : Null_d tar (ι w) P' v
    · intro k hk
      obtain_dep ⟨A,op,l,sub⟩ := no.2 _ hk
      exact ⟨A,⟨op,l⟩,fun _ h _ => sub _ h⟩
    have hv := (random.1 _).mpr ⟨mv,no⟩
    have vs := (random.2.1.2.2.2.1 _ hv _ hs).mpr (fun _ h => ((meet _).mp h).1)
    apply bound
    apply (section_inter Z ord step big reg alg gen va vt gb random.2.2.1 hx (cm.2 _ _ ui).2.1 m v).mpr
    exact ⟨hit_lower Z ord step big reg gen va vt gb random.2.2.1 hx sx ⟨hv,proper ez hv,vs⟩,
      (clopen_hits Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random ui ne exp v).mpr
        ⟨hv,almost_incl ez nat P' (fun _ h => ((meet _).mp h).2)⟩⟩
  intro k hk
  obtain_dep ⟨W,ew,cut⟩ := sv _ hk
  refine ⟨W,ew,?_⟩
  intro x xs no
  exact cut _ ((meet _).mpr ⟨xs,Classical.byContradiction fun miss => no
    ((un _).mpr (.inr ((outside' _).mpr ⟨ms.1 _ xs,miss⟩)))⟩) (fun h => no ((un _).mpr (.inl h)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
