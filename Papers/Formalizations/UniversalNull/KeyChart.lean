import Formalizations.UniversalNull.DisjointKeys
import Formalizations.UniversalNull.SpatialBook

/-! The exact action on the data in a single key. Its continuity and both null-set bounds use the prefix rule for the labelled permutation. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}
variable {F₀ B₀ R₀ I₀ J₀ Φ₀ Ψ₀ Γ₀ G₀ : M.Domain}
variable (grp : AutGroup_d M X R F₀) (sub : M.MemberSubset F₀ F)
    (rep : LabelAction_d pairs F₀ Y T G Γ) (alg : BooleanZF.Cba_d pairs Y T o)
open RandomInput
variable (hi : M.mem i w) (hn : M.mem n w) (fp : Pieces_d pairs w P X n f)

section
variable (M : Structure.{u})
set_predicate FixesKeys_d / fixesKeys_m (f) in M :=
  ⟪∀ i x j y, Prefix.point_sat_l(f,i,x,j,y) → Formula.satisfies_extensionalEq_iff_eq(i,j)⟫
set_predicate KeyChart_d / keyChart_m (i f h) in M :=
  ⟪∀ x y, entry_sat_l(x,y,h) ↔ Prefix.point_sat_l(f,i,x,i,y)⟫
end

include cart fp hi in
theoremₛ key_chart (fix : FixesKeys_d M f) : ∃ h, fn h P P ∧ KeyChart_d M i f h := by
  obtainₛ h,ff,read := ⟪x ∈ P ↦ y ∈ P | Prefix.point_sat_l(f,i,x,i,y)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨j,_,y,_,xy⟩ := point_at Z cart fp hi hx
    have eq := fix _ _ _ _ xy
    subst j
    exact ⟨y,xy⟩
  case unique => exact fun _ _ _ _ xy xz => (Prefix.point_unique Z fp xy xz).2
  case bound => exact fun _ _ _ xy => (point_domain Z cart fp xy).2.2.2
  exact ⟨h,ff,fun x y => (read x y).trans
    ⟨And.right,fun xy => ⟨(point_domain Z cart fp xy).2.1,xy⟩⟩⟩

include hw py cart fp hi hn in
theoremₛ key_regular (ff : fn h P P) (chart : KeyChart_d M i f h) :
    RandomInput.Uniform_d M w h ∧ LocalBits_d M w P h := by
  constructor
  · intro m hm
    obtain_dep ⟨d,hd,_,_,law⟩ := Prefix.modulus Z hw py cart hn fp hm
    refine ⟨d,hd,?_⟩
    intro x y u v xy uv xu
    obtain_dep ⟨t,_,ut,yt⟩ := law i hi x (ff.input_mem_of_pairMember xy) i hi y
      (ff.output_mem_of_pairMember xy) ((chart _ _).mp xy) u (ff.input_mem_of_pairMember uv) xu
    exact ff.1.2 _ _ _ ((chart _ _).mpr ut) uv ▸ yt
  refine ⟨n,hn,n,hn,?_⟩
  intro x hx k hk out
  by_cases ins : M.mem i n
  · obtain_dep ⟨y,_,xy⟩ := ff.2.2 _ hx
    obtain_dep ⟨a,ha,b,hb,_,rule⟩ := (fp.2 _ _ _ _ ((chart _ _).mp xy)).2 ins
    have wo := hw.isOrdinal kp
    have nw := wo.transitive.memberSubset hn
    have below := (wo.mem hn).transitive.memberSubset ha
    have off : ¬ M.mem k b := fun t => out ((wo.mem hn).transitive b hb k t)
    obtain_dep ⟨l,hl,copy⟩ := rule_copy Z (P := P) (a := x) (b := y) hw (nw _ ha) (nw _ hb) hk off
    refine ⟨l,hl,?_⟩
    intro u v uv xu
    obtain_dep ⟨s,hs,su⟩ := strip Z hw py (trim below xu)
    obtain_dep ⟨v',hv',sv'⟩ := attach Z hw py (nw _ hb) y s
    have eq := ff.1.2 u v' v ((chart _ _).mpr
      (rule u (ff.input_mem_of_pairMember uv) v' hv' ⟨s,hs,su,sv'⟩)) uv
    subst v'
    exact copy u v ⟨s,hs,su,sv'⟩
  refine ⟨k,hk,?_⟩
  intro u v uv _
  have eq := ((fp.2 _ _ _ _ ((chart _ _).mp uv)).1 (.inl ins)).2
  subst v
  exact Iff.rfl

include hw py cart fp hi hn in
theoremₛ key_admissible (fix : FixesKeys_d M f) (ff : fn h P P) (chart : KeyChart_d M i f h) :
    ∃ r, Admissible_d pairs w P h r := by
  obtain_dep ⟨g,gp,rev⟩ := reverse_pieces Z fp
  have back : FixesKeys_d M g := fun _ _ _ _ t => (fix _ _ _ _ ((rev _ _ _ _).mp t)).symm
  obtain_dep ⟨r,fr,read⟩ := key_chart Z cart hi gp back
  obtain ⟨a,b⟩ := key_regular Z hw py cart hi hn fp ff chart
  obtain ⟨c,d⟩ := key_regular Z hw py cart hi hn gp fr read
  exact ⟨r,local_admissible Z hw py ⟨ff,fr,
    fun x y => (chart x y).trans ((rev i y i x).symm.trans (read y x).symm),a,c⟩ b d⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
