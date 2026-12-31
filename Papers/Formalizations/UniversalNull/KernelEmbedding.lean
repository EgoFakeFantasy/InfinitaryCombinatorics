import Formalizations.UniversalNull.KernelTrace
import Formalizations.UniversalNull.CorePath
import Formalizations.UniversalNull.SectionExtension
import Formalizations.UniversalNull.PartAdjunction
import Formalizations.UniversalNull.ConeExtension

/-! Pull back through any complete Boolean homomorphism. Restrict to the complement of the kernel, then compare the cone extension with the full source. -/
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
open Forest Insertion BooleanZF Birth
variable (alg : Cba_d pairs B S z) (pos : PositivePart_d M B S z D R)
    (ba : Cba_d pairs A V z) (part : PositivePart_d M A V z E T)
    (hom : Cbh_d pairs B S z A V z h)

    (hb : M.mem b D) (top : ∀ x, M.mem x D → ent x b R)
    {Γ : M.Domain → Prop} (gen : Generic_d M E T E Γ) (gc : Γ c)
local_alias "dst" => extension_l M zf E T E Γ
local_alias "src" => extension_l M zf D R D
variable (ι : M.Domain → (dst).Domain)
    (chk : ∀ x a, Check_d M c x a → Qval_d M E T E Γ a (ι x))

include alg pos ba part hom hb top gen gc chk in
theoremₛ kernel_embedding :
    ∃ Ξ, Generic_d M D R D Ξ ∧ (∀ x y, ent x y h → (Ξ x ↔ Γ y)) ∧
      ∃ e : M.Domain → (src Ξ).Domain,
        (∀ x a, Check_d M b x a → Qval_d M D R D Ξ a (e x)) ∧
        Function.Injective e ∧ (∀ x a, (src Ξ).mem a (e x) ↔ ∃ y, M.mem y x ∧ e y = a) ∧
        ∃ j : (src Ξ).Domain → (dst).Domain, Function.Injective j ∧
          (∀ x a, (dst).mem a (j x) ↔ ∃ y, (src Ξ).mem y x ∧ j y = a) ∧
          ∀ x, j (e x) = ι x := by
  obtain_dep ⟨_,_,u,K,G,_,_,_,neg,cut,restrict,small,embed,inj,_,_,sur⟩ :=
    hom.kernel_l pairs zf alg ba.toBoolean_d
  obtain_dep ⟨C,L,low⟩ := positive_part Z K S z
  have ord := part_order Z alg (fun _ h => h) pos
  have ot := part_order Z ba (fun _ h => h) part
  have oc := part_order Z small (fun _ h => h) low
  obtain_dep ⟨q,I,pr,_,sec,law⟩ := positive_section Z small low.1 ba embed inj.2 part.1
  have pp := part_projection Z low part pr
  have sc := part_section Z low part pr sec
  let Ω := projected M C L q Γ
  have go : Generic_d M C L C Ω := project_generic Z oc pp gen
  have trace : ∀ p y, M.mem p C → ent p y G → (Ω p ↔ Γ y) := by
    intro p y pc py
    change projected M C L q Γ p ↔ Γ y
    rw [← section_pull Z oc sc gen]
    have pi := (law _ _).mpr ⟨pc,py⟩
    exact ⟨fun ⟨x,px,gx⟩ => sc.1.1.2 _ _ _ px pi ▸ gx,fun gy => ⟨y,pi,gy⟩⟩
  have cd p (hp : M.mem p C) : M.mem p D :=
    (pos.1 _).mpr ⟨((cut _).mp ((low.1 _).mp hp).1).1,((low.1 _).mp hp).2⟩
  have up p (hp : M.mem p C) : ent p u S := ((cut _).mp ((low.1 _).mp hp).1).2
  have uk := (cut _).mpr ⟨neg.1,alg.order.refl _ neg.1⟩
  obtain_dep ⟨p,gp⟩ := go.inhabited
  have pc := (go.proper _ gp).1
  have uc := (low.1 _).mpr ⟨uk,fun eq => ((low.1 _).mp pc).2
    (small.order.antisymm _ _ ((low.1 _).mp pc).1 small.bot_mem (eq ▸ up _ pc)
      (small.bot_le _ ((low.1 _).mp pc).1))⟩
  have cu := cd _ uc
  have upper p (hp : M.mem p C) := (low.2 _ _).mpr ⟨hp,uc,up _ hp⟩
  have cone : ∀ x, M.mem x C ↔ M.mem x D ∧ ent x u R := by
    intro x
    refine ⟨fun hx => ⟨cd _ hx,(pos.2 _ _).mpr ⟨cd _ hx,cu,up _ hx⟩⟩,?_⟩
    rintro ⟨hd,xu⟩
    obtain ⟨xb,nz⟩ := (pos.1 _).mp hd
    exact (low.1 _).mpr ⟨(cut _).mpr ⟨xb,((pos.2 _ _).mp xu).2.2⟩,nz⟩
  have le : ∀ p q, ent p q L ↔ M.mem p C ∧ M.mem q C ∧ ent p q R := by
    intro p q
    apply (low.2 _ _).trans
    exact ⟨fun ⟨a,b,l⟩ => ⟨a,b,(pos.2 _ _).mpr ⟨cd _ a,cd _ b,l⟩⟩,
      fun ⟨a,b,l⟩ => ⟨a,b,((pos.2 _ _).mp l).2.2⟩⟩
  have gs := cone_generic Z ord cu cone le go
  have gb : ConeUp M D R Ω b := ⟨hb,p,gp,top _ (cd _ pc)⟩
  obtain_dep ⟨e,ce,ef,ei⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨a,ca,_,_,m,mi,mf,same,_⟩ := section_extension Z oc ot pp uc upper gen sc gc ι chk
  obtain_dep ⟨r,ri,rf,agree⟩ := cone_extension Z ord oc cu cone le go a ca e ce gb
  exact ⟨_,gs,fun _ _ xy => kernel_trace Z alg pos ba part hom cut restrict sur low gen go trace neg.1 xy,
    e,ce,ei,ef,m ∘ r,mi.comp ri,composite_full r rf m mf,fun x => (congrArg m (agree x)).trans (same x)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
