import Formalizations.UniversalNull.OpenColumns
import Formalizations.UniversalNull.InputChange

/-! A substitution fixing the base respects order on each generic fibre. Its kernel consists precisely of the sections missing the range on that fibre. -/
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
theoremₛ section_kernel (hr : M.mem r D) (xx : ent X x χ) (hx : hit X s') (sr : hit r s') :
    ∃ t, hit x t := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,pr,coord,reg,alg,_,_,_,ff,col,_⟩ := st
  obtain ⟨hom,keep,_,ker⟩ := change
  have hX := hom.function.input_mem_of_pairMember xx
  have hd := hom.function.output_mem_of_pairMember xx
  by_contra no
  obtain_dep ⟨p,i,u,gp,pi,m,uz⟩ := local_section_order Z ord step big reg alg pr coord col
    gen va vt gb oa ff hd alg.bot_mem (fun t h => (no ⟨t,h⟩).elim)
  have hi := ff.output_mem_of_pairMember pi
  obtain_dep ⟨d,cut⟩ := alg.meet _ _ hX hi
  obtain_dep ⟨v,_,dv⟩ := hom.function.2.2 _ cut.1
  have eq := (hom.meet _ _ _ _ _ _ xx (keep _ _ pi) dv cut).unique_l pairs alg.order m
  have zero := eq.trans (alg.order.antisymm _ _ m.1 alg.bot_mem uz (alg.bot_le _ m.1))
  have empty := (ker _ cut.1).mp (zero ▸ dv)
  have hs := Prefix.fiber_member Z ord step reg gen va gb hX hx
  have si := (column_hits Z gen va vt gb stage pi s').mpr ⟨hs,gp⟩
  have sd := (section_inter Z ord step big reg alg gen va vt gb oa hX hi cut s').mpr ⟨hx,si⟩
  obtain_dep ⟨y,_,_,yz,_⟩ := (section_inter Z ord step big reg alg gen va vt gb oa cut.1 hr empty s').mpr
    ⟨sd,sr⟩
  exact reg.2.1 _ yz

include Z ord gen va vt gb oa stage change in
theoremₛ section_monotone (xx : ent X x χ) (yy : ent Y y χ)
    (incl : ∀ t, hit X t → hit Y t) (sx : hit x s') : hit y s' := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,pr,coord,reg,alg,_,_,_,ff,col,_⟩ := st
  have hom := change.1
  have hx := hom.function.input_mem_of_pairMember xx
  have hy := hom.function.input_mem_of_pairMember yy
  have dx := hom.function.output_mem_of_pairMember xx
  obtain_dep ⟨p,i,d,gp,pi,m,dy⟩ := local_section_order Z ord step big reg alg pr coord col
    gen va vt gb oa ff hx hy incl
  have hs := Prefix.fiber_member Z ord step reg gen va gb dx sx
  have si := (column_hits Z gen va vt gb stage pi s').mpr ⟨hs,gp⟩
  obtain_dep ⟨v,_,dv⟩ := hom.function.2.2 _ m.1
  have cut := hom.meet _ _ _ _ _ _ xx (change.2.1 _ _ pi) dv m
  have vy := hom.toBh_d.mono_l pairs alg.toBoolean_d alg.toBoolean_d dv yy dy
  obtain_dep ⟨u,a,t,uv,ga,ua,h⟩ := (section_inter Z ord step big reg alg gen va vt gb oa
    dx (ff.output_mem_of_pairMember pi) cut s').mpr ⟨sx,si⟩
  exact ⟨u,a,t,((reg.2.2 _ _).mp vy).2.2 _ uv,ga,ua,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
