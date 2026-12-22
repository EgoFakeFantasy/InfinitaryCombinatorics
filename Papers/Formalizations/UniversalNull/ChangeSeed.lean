import Formalizations.UniversalNull.ChangeFibre

/-! Lift a positive condition in the range to the substituted section. Every compatible test downstairs reflects to a refinement of the original condition. No ground-model representative of the condition is assumed. -/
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

include Z ord gen va vt gb oa stage change in
theoremₛ reflect_overlap (xx : ent X x χ) (yy : ent Y y χ)
    (sx : hit x s') (sy : hit y s') : ∃ t, hit X t ∧ hit Y t := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,alg,_⟩ := st
  have hom := change.1
  have hx := hom.function.input_mem_of_pairMember xx
  have hy := hom.function.input_mem_of_pairMember yy
  obtain_dep ⟨m,cut⟩ := alg.meet _ _ hx hy
  obtain_dep ⟨d,_,md⟩ := hom.function.2.2 _ cut.1
  have sec := (section_inter Z ord step big reg alg gen va vt gb oa
    (hom.function.output_mem_of_pairMember xx) (hom.function.output_mem_of_pairMember yy)
    (hom.meet _ _ _ _ _ _ xx yy md cut) s').mpr ⟨sx,sy⟩
  by_contra no
  have bad := section_monotone Z ord gen va vt gb oa stage change md hom.zero
    (fun t h => (no ⟨t,(section_inter Z ord step big reg alg gen va vt gb oa hx hy cut t).mp h⟩).elim) sec
  obtain_dep ⟨p,_,_,pz,_⟩ := bad
  exact reg.2.1 _ pz

include Z ord gen va vt gb oa stage change in
theoremₛ change_seed (hr : M.mem r D) (sr : hit r s') :
    ∃ t, (Ext).mem t A' ∧ (∀ Y y, ent Y y χ → hit Y s' → hit y t) ∧
      ∀ Y y, ent Y y χ → ∀ u, Below_d (Ext) A' T' A' u t → hit y u →
        ∃ v, Below_d (Ext) A' T' A' v s' ∧ hit Y v := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,_⟩ := st
  have hs := Prefix.fiber_member Z ord step reg gen va gb hr sr
  obtain_dep ⟨a,p,v,ac,gp,ap,val⟩ := (two_step_fiber_l ord zf gen step gb va _).mp hs
  obtain_dep ⟨X,op,ax,least⟩ := ropen_condition_l zf big ac (proper Z ac)
  obtain_dep ⟨L,ol,sl,last⟩ := ropen_condition_l (ZFC.models_zf_l ez) oa hs (proper ez hs)
  have loc : Rpr_d A' T' A' s' L := ⟨ol,sl,last⟩
  have pr : Rpr_d C S C a X := ⟨op,ax,least⟩
  have sectionX := principal_hits Z ord step big reg gen va vt gb oa pr ap gp val loc
  obtain_dep ⟨x,hx,xx⟩ := change.1.function.2.2 _ ((reg.1 _).mpr op)
  obtain_dep ⟨t,tx⟩ := section_kernel Z ord gen va vt gb oa stage change hr xx
    ((sectionX _).mpr sl) sr
  refine ⟨t,Prefix.fiber_member Z ord step reg gen va gb hx tx,?_,?_⟩
  · intro Y y yy sy
    apply section_monotone Z ord gen va vt gb oa stage change xx yy _ tx
    intro u ux
    have ul := (sectionX _).mp ux
    exact Prefix.fiber_regular Z ord step big reg gen va vt gb
      (change.1.function.input_mem_of_pairMember yy) (ol.1 _ ul).1
      (fun z hz zu => ⟨s',sy,loc.dense_l (ZFC.models_zf_l ez) oa ul z ⟨hz,proper ez hz,zu⟩⟩)
  intro Y y yy u ut uy
  have ux := hit_lower Z ord step big reg gen va vt gb oa hx tx ut
  obtain_dep ⟨d,dx,dy⟩ := reflect_overlap Z ord gen va vt gb oa stage change xx yy ux uy
  have dl := (sectionX _).mp dx
  have hd := ol.1 _ dl
  obtain_dep ⟨j,jd,js⟩ := loc.dense_l (ZFC.models_zf_l ez) oa dl d (below_refl_l oa hd.1 hd.2)
  exact ⟨j,⟨jd.1,jd.2.1,js⟩,hit_lower Z ord step big reg gen va vt gb oa
    (change.1.function.input_mem_of_pairMember yy) dy jd⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
