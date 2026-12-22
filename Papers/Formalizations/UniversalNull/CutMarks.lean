import Formalizations.UniversalNull.CutSeparation
import Formalizations.UniversalNull.MarkAgreement
import Formalizations.UniversalNull.SlicePartition

/-! Equality of masked means rules out incompatible digits on intersecting Boolean values. -/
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
open Forest Insertion Samples.Disintegration RandomInput
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)
variable (alg : Cba_d pairs B S z) (pan : Panel_d pairs B S z J F)
local_alias "votes" => Samples.Vote_d M F
variable (pr : Probability_d pairs w B S z σ) (exh : Exhaustive_d pairs w B S z σ)
open Compression
variable (cost : ∀ x r s, ent x r σ → Limit_d pairs w H F x s → ValueEq_d M r s)
local_alias "restrictedTo" => fun f W => ∀ x r, ent x r W → CutMean_d pairs r x f H F J w
variable (reg : Forest.Regular_d M D R B S z)
    (tab : Pricing.Table_d M w A B T) (tab' : Pricing.Table_d M w C B U)
    (hx : M.mem x A) (hy : M.mem y C)
    (colx : Column_d pairs w J F T x f) (b' : Column_d pairs w J F U y g)

theoremₛ mesh_allowance (i l : Mesh Z hw) (h : i ≤ l+1) :
    ∀ t, M.mem t i.val → M.mem t l.val ∨ t = l.val := by
  intro t ti
  have tl : M.mem t (l+1).val := by
    rcases (Mesh.le_iff_mem_eq _ _).mp h with m|e
    · exact (l+1).cardinal.1.transitive _ m t ti
    exact e ▸ ti
  exact ((Mesh.succ l t).mp tl).imp_right (Z.1.eq_of_same_members _ _)

include colx in
theoremₛ term_on_mark (n i : Mesh Z hw) (mk : Mark_d M T x n.val i.val X)
    (hj : M.mem j J) (v : votes X j) : term Z colx.1 n hj = i := by
  obtain ⟨V,jv,xv⟩ := v
  have rd := reading_at Z colx hj jv
  exact Mesh.ext (digit_at rd.1 (n := n) ((rd.2 _ n.mem _ i.mem).mpr ⟨X,xv,mk⟩))

include hw alg pan tr ultra reg colx b' tab tab' hx hy pr exh cost in
theoremₛ cut_marks (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (gen : ∀ H, Old_d pairs B S z H → M.MemberSubset Q H → M.MemberSubset B H)
    (top : ∀ x, Bsup_d pairs B S B x → M.mem x Q)
    (same : ∀ x, M.mem x Q → ∀ r s, CutMean_d pairs r x f H F J w →
      CutMean_d pairs s x g H F J w → ValueEq_d M r s) :
    MarkAgreement_d M w T x U y := by
  rintro m hm k hk l hl X Y mx my ⟨p,px,py⟩
  let n : Mesh Z hw := ⟨m,hm⟩
  let i : Mesh Z hw := ⟨k,hk⟩
  let d : Mesh Z hw := ⟨l,hl⟩
  have xb := mark_mem tab hx hm hk mx
  have yb := mark_mem tab' hy hm hl my
  obtain_dep ⟨V,meet⟩ := alg.meet _ _ xb yb
  have live : V ≠ z := fun eq => reg.2.1 p (eq ▸
    (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d xb yb meet p).mpr ⟨px,py⟩)
  obtain_dep ⟨r,s,cf,cg,eq⟩ := cut_generators Z hw tr ultra colx.1 b'.1 alg pan pr exh cost
    sub closed gen top same meet.1
  have fixed j (hj : M.mem j J) (v : votes V j) :
      term Z colx.1 n hj = i ∧ term Z b'.1 n hj = d := by
    obtain ⟨L,jl,vl⟩ := v
    obtain ⟨xl,yl⟩ := ((pan.choose_spec.2.2 _ _ jl).2.2.1 _ xb _ yb _ meet).mp vl
    exact ⟨term_on_mark Z hw colx n i mx hj ⟨L,jl,xl⟩,term_on_mark Z hw b' n d my hj ⟨L,jl,yl⟩⟩
  constructor
  · apply mesh_allowance Z hw i d
    apply le_of_not_gt
    intro gap
    apply live
    apply cut_separation Z hw tr ultra b'.1 colx.1 pr cost meet.1 cg cf eq.1 n
    intro j hj v
    rw [(fixed j hj v).1,(fixed j hj v).2]
    exact gap
  apply mesh_allowance Z hw d i
  apply le_of_not_gt
  intro gap
  apply live
  apply cut_separation Z hw tr ultra colx.1 b'.1 pr cost meet.1 cf cg eq.2 n
  intro j hj v
  rw [(fixed j hj v).1,(fixed j hj v).2]
  exact gap

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
