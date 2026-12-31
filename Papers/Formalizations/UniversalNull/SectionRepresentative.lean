import Formalizations.UniversalNull.OpenTiles
import Formalizations.UniversalNull.PrincipalSections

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

include ord gen va vt gb chk inj all nat random stage in
theoremₛ section_rep (hx : M.mem X D) :
    ∃ Y, Meas_d tar (ι w) P' Y ∧
      ∀ s, hit X s ↔ (Ext).mem s A' ∧ Almost_d tar (ι w) P' s Y := by
  obtain_dep ⟨_,hb,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,_⟩ := stage
  obtain_dep ⟨G,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := R) (z := B) (U := Ω) ng.1
  have trace := gname_value_l zf ord gen ng vg ι chk
  have oa := random.2.2.1
  obtain_dep ⟨K',H',z',fam,empty,order,alg⟩ := ropen_completion_l (ZFC.models_zf_l ez) oa
  have ro : Forest.Regular_d (Ext) A' T' K' H' z' := ⟨fam,empty,order⟩
  obtain_dep ⟨u,ff,read⟩ := section_map Z ord step big reg gen va vt gb oa ro ι inj all trace chk
  obtain_dep ⟨x,hx',xx⟩ := ff.2.2 _ ((mem').mpr hx)
  obtain_dep ⟨Y,my,rep⟩ := open_represents ez nat random ((fam _).mp hx')
  exact ⟨Y,my.1,fun s => (((read _ hx _).mp xx s).symm.trans (rep s))⟩

include ord gen va vt gb nat random stage in
theoremₛ complement_bound (hx : M.mem X D) (neg : BooleanZF.Imp_d pairs D V X z Y)
    (mx : Meas_d tar (ι w) P' X')
    (rep : ∀ s, hit X s ↔ (Ext).mem s A' ∧ Almost_d tar (ι w) P' s X')
    (cut : ∀ x, (Ext).mem x Y' ↔ (Ext).mem x P' ∧ ¬ (Ext).mem x X')
    (hs : hit Y s') : Almost_d tar (ι w) P' s' Y' := by
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,alg,_⟩ := stage
  have oa := random.2.2.1
  have sa := Prefix.fiber_member Z ord step reg gen va gb neg.1 hs
  have ms := ((random.1 _).mp sa).1
  have nz := preserves_zfc_l ord Z gen
  obtainₛ L,read := ⟪x ∈ s' | x ∈ X'⟫
  apply (almost_null ez ms.1 (A := L) (Y := Y') (by
    intro x
    rw [read]
    exact and_congr_right fun h => by rw [cut,and_iff_right (ms.1 x h),not_not])).mpr
  by_contra pos
  have ha := (random.1 _).mpr ⟨measurable_inter ez nat random.2.1.1 ms mx read,pos⟩
  have yL := hit_lower Z ord step big reg gen va vt gb oa neg.1 hs
    (show Below_d Ext A' T' A' L s' from ⟨ha,proper ez ha,(random.2.1.2.2.2.1 _ ha _ sa).mpr
      (fun x h => ((read x).mp h).1)⟩)
  have xL := (rep L).mpr ⟨ha,almost_incl ez nat P' (fun x h => ((read x).mp h).2)⟩
  obtain_dep ⟨d,m⟩ := alg.meet _ _ hx neg.1
  have eq := (alg.toBoolean_d.neg_test_l pairs hx hx neg m).mp (alg.order.refl _ hx)
  obtain_dep ⟨u,_,_,ud,_⟩ := (section_inter Z ord step big reg alg gen va vt gb oa hx neg.1 m L).mpr ⟨xL,yL⟩
  exact reg.2.1 u (eq ▸ ud)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
