import Formalizations.UniversalNull.ClosedAlgebra
import Formalizations.UniversalNull.PartAdjunction
import Formalizations.UniversalNull.OrbitProduct

/-! Restriction of a complete Boolean embedding to closed subalgebras, together with the induced projection and section on their positive parts. -/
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
open BooleanZF Compression Insertion Support
variable (src : Cba_d pairs D V z) (dst : Cba_d pairs A R o)
    (old : Old_d pairs D V z Q) (new : Old_d pairs A R o U)
    (hom : Cbh_d pairs D V z A R o g)
    (inj : ∀ x y t, ent x t g → ent y t g → x = y)
    (keep : ∀ x y, ent x y g → M.mem x Q → M.mem y U)
    (small : PositivePart_d M Q V z B T) (big : PositivePart_d M U R o C S)

include src old in
theoremₛ closed_sup_ambient (sub : M.MemberSubset E Q) (sup : Bsup_d pairs Q V E x) :
    Bsup_d pairs D V E x := by
  obtain_dep ⟨y,sy⟩ := src.sup E (fun _ h => old.1 _ (sub _ h))
  have eq := src.order.antisymm _ _ sy.1 (old.1 _ sup.1)
    (sy.2.2 _ (old.1 _ sup.1) sup.2.1) (sup.2.2 _ (old.2.1 _ sub _ sy) sy.2.1)
  exact eq ▸ sy

include src dst old new hom keep in
theoremₛ closed_embedding :
    ∃ h, Cbh_d pairs Q V z U R o h ∧ ∀ x y, ent x y h ↔ M.mem x Q ∧ ent x y g := by
  obtainₛ h,ff,read := ⟪x ∈ Q ↦ y ∈ U | entry_sat_l(x,y,g)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,_,xy⟩ := hom.function.2.2 _ (old.1 _ hx)
    exact ⟨y,xy⟩
  case unique => exact fun _ _ _ _ => hom.function.1.2 _ _ _
  have ord := closed_order Z src old
  refine ⟨h,⟨⟨ff,(read _ _).mpr ⟨(closed_algebra Z src old).bot_mem,hom.zero⟩,?_,?_⟩,?_⟩,read⟩
  · intro a b m x y t ax by' mt meet
    obtain ⟨ha,ax'⟩ := (read _ _).mp ax
    obtain ⟨hb,by''⟩ := (read _ _).mp by'
    obtain_dep ⟨d,cut⟩ := src.meet a b (old.1 _ ha) (old.1 _ hb)
    have eq := (closed_meet Z old ha hb cut).unique_l pairs ord meet
    subst d
    exact closed_meet Z new (ff.output_mem_of_pairMember ax) (ff.output_mem_of_pairMember by')
      (hom.meet _ _ _ _ _ _ ax' by'' ((read _ _).mp mt).2 cut)
  · intro a b x y ax by' neg
    obtain ⟨ha,ax'⟩ := (read _ _).mp ax
    obtain_dep ⟨d,cut⟩ := src.imp a z (old.1 _ ha) src.bot_mem
    have eq := (closed_imp Z src old ha cut (old.2.2.2 _ ha _ cut)
      (fun _ _ => Iff.rfl)).unique_l pairs ord neg
    subst d
    exact closed_imp Z dst new (ff.output_mem_of_pairMember ax)
      (hom.neg _ _ _ _ ax' ((read _ _).mp by').2 cut) (ff.output_mem_of_pairMember by')
      (fun _ _ => Iff.rfl)
  intro E x y sub sup xy
  obtain ⟨upper,least⟩ := hom.sup E x y (fun _ h => old.1 _ (sub _ h))
    (closed_sup_ambient Z src old sub sup) ((read _ _).mp xy).2
  exact ⟨fun _ _ he ht => upper _ _ he ((read _ _).mp ht).2,
    fun _ hu bound => least _ (new.1 _ hu) (fun _ _ he ht => bound _ _ he
      ((read _ _).mpr ⟨sub _ he,ht⟩))⟩

include src dst old new hom inj keep small big in
theoremₛ closed_section :
    ∃ p f, ProjectSection_d pairs C S B T p f ∧ ∀ x y, ent x y f ↔ M.mem x B ∧ ent x y g := by
  obtain_dep ⟨h,ch,read⟩ := closed_embedding Z src dst old new hom keep
  obtainₛ f,ff,rule := ⟪x ∈ B ↦ y ∈ C | entry_sat_l(x,y,g)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,_,xy⟩ := hom.function.2.2 _ (old.1 _ ((small.1 _).mp hx).1)
    exact ⟨y,xy⟩
  case unique => exact fun _ _ _ _ => hom.function.1.2 _ _ _
  case bound =>
    intro x y hx xy
    obtain ⟨xq,nx⟩ := (small.1 _).mp hx
    exact (big.1 _).mpr ⟨keep _ _ xy xq,fun eq => nx (inj _ _ _ (eq ▸ xy) hom.zero)⟩
  obtain_dep ⟨p,pr,sec,_⟩ := part_adjunction Z (closed_algebra Z src old)
    (closed_algebra Z dst new) small big ch
    (fun _ _ _ xt yt => inj _ _ _ ((read _ _).mp xt).2 ((read _ _).mp yt).2) ff
    (fun _ _ xy => (read _ _).mpr ⟨((small.1 _).mp (ff.input_mem_of_pairMember xy)).1,
      ((rule _ _).mp xy).2⟩)
  exact ⟨p,f,⟨pr,sec⟩,rule⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
