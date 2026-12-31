import Formalizations.UniversalNull.OccurrenceName
import Formalizations.UniversalNull.SectionBase

/-! Endpoint and cylinder identities for the integrated probability. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

variable (fg : (Ext).IsSetFunctionFromTo tar G' (ι D) K')
    (fib : ∀ Y, M.mem Y D → ∀ y, Entry_d Ext (ι Y) y G' ↔ ∀ s, (Ext).mem s y ↔ hit Y s)
    (price : Probability_d tar (ι w) K' H' z' g')

include ord step big reg gen va vt gb pr coord base emb ro inj all read fg fib price in
theoremₛ section_end {x y r : (Ext).Domain} (hx : (Ext).mem x (ι D))
    (xy : Entry_d Ext x y G') (yr : Entry_d Ext y r g') :
    (x = ι z → ∀ n k, Entry_d Ext n k r → ∀ i, ¬ (Ext).mem i k) ∧
    ((∀ d, (Ext).mem d (ι D) → Entry_d Ext d x (ι V)) →
      ∀ n k, Entry_d Ext n k r → k = n) ∧
    ∀ U, Entry_d Ext U x (ι F) → ∀ n k, Entry_d Ext n k r →
      ((∃ p, (Ext).mem p Γ ∧ (Ext).mem p U) → k = n) ∧
      (¬ (∃ p, (Ext).mem p Γ ∧ (Ext).mem p U) → ∀ i, ¬ (Ext).mem i k) := by
  obtain_dep ⟨Y,hy,rfl⟩ := (all D _).mp hx
  have cut := (fib Y hy _).mp xy
  have yc := fg.output_mem_of_pairMember xy
  obtain ⟨_,zero,one,_⟩ := price.2.1 _ _ yr
  have empty (e : ∀ s, ¬ hit Y s) : y = z' :=
    (ez).1.eq_of_same_members y z' fun s => ⟨fun h => (e _ ((cut _).mp h)).elim,
      fun h => (ro.2.1 _ h).elim⟩
  have full (g : ∀ s, (Ext).mem s A' → hit Y s) : ∀ d, (Ext).mem d K' → Entry_d Ext d y H' :=
    fun _ h => (ro.2.2 _ _).mpr ⟨h,yc,fun s hs => (cut _).mpr (g _ ((((ro.1 _).mp h).1 _ hs).1))⟩
  refine ⟨fun eq => zero (empty ?_),?_,?_⟩
  · rintro s ⟨d,_,_,dy,_⟩
    exact reg.2.1 d (inj eq ▸ dy)
  · intro top
    have cy := (edge _ _ _).mpr (top _ ((member).mpr ((reg.1 _).mpr (Forest.full_open Z C S))))
    apply one (full ?_)
    intro s hs
    obtain_dep ⟨x,p,u,hc,gp,xp,vu⟩ := (two_step_fiber_l ord zf gen step gb va _).mp hs
    exact ⟨x,p,u,((reg.2.2 _ _).mp cy).2.2 x hc,gp,xp,vu⟩
  intro U uy n k nk
  obtain_dep ⟨X,L,xl,rfl,eq⟩ := image_entry_pull_l kp (ez).1 ι inj all uy
  have xy : ent X Y F := inj eq ▸ xl
  have h := section_base Z ord step big pr coord base emb gen va vt gb xy
  have g := trace_hit ι read inj all X
  exact ⟨fun pos => one (full (fun s hs => (h s).mpr ⟨hs,g.mp pos⟩)) n k nk,
    fun neg => zero (empty (fun s hs => neg (g.mpr ((h s).mp hs).2))) n k nk⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
