import Formalizations.UniversalNull.CutProfile
import Formalizations.UniversalNull.SqueezeBounds
import Formalizations.UniversalNull.MeanSum
import Formalizations.UniversalNull.VoterPrice

/-! The restricted integral is finitely additive even when the panel is supported on non-generic ultrafilters. -/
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
open Forest Insertion RandomInput
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)
variable (alg : Cba_d pairs B S z) (pan : Panel_d pairs B S z J F)
local_alias "votes" => Samples.Vote_d M F

include pf in
theoremₛ accepted_term (cut : CutProfile_d pairs w J F f x g)
    (hj : M.mem j J) (yes : votes x j) (n : Mesh Z hw) :
    term Z cut.1 n hj = term Z pf n hj := by
  have eq := (pf j hj).choose_spec.2.2 _ ((cut.2 _ hj _ (voter_entry Z cut.1 hj)).1 yes)
  apply Mesh.ext
  exact digit_at (voter_real Z cut.1 hj) (n := n) (eq.symm ▸ digit_entry (voter_real Z pf hj) n)

theoremₛ rejected_term (cut : CutProfile_d pairs w J F f x g)
    (hj : M.mem j J) (no : ¬ votes x j) (n : Mesh Z hw) :
    term Z cut.1 n hj = 0 := by
  exact mesh_zero Z (fun i hi => (cut.2 _ hj _ (voter_entry Z cut.1 hj)).2 no
    ⟨_,_,digit_entry (voter_real Z cut.1 hj) n,i,hi⟩)

include hw pf alg pan in
theoremₛ split_votes (hx : M.mem x B) (hy : M.mem y B)
    (dis : Meet_d pairs B S x y z) (join : Join_d pairs B S x y v)
    (a : CutProfile_d pairs w J F f x g) (b : CutProfile_d pairs w J F f y h)
    (c : CutProfile_d pairs w J F f v k) (hj : M.mem j J) :
    RealSum_d pairs w (atVoter Z a.1 hj) (atVoter Z b.1 hj) (atVoter Z c.1 hj) := by
  obtain_dep ⟨_,_,ff,states⟩ := pan
  obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
  have st := states j U ju
  have vote q : votes q j ↔ M.mem q U :=
    ⟨fun ⟨T,jt,qt⟩ => (ff.1.2 _ _ _ jt ju) ▸ qt,fun qu => ⟨U,ju,qu⟩⟩
  have union : votes v j ↔ votes x j ∨ votes y j := by
    rw [vote v,vote x,vote y]
    exact state_join Z (Forest.finitary Z alg) st hx hy join
  apply real_sum (voter_real Z a.1 hj) (voter_real Z b.1 hj) (voter_real Z c.1 hj)
    (0 : Mesh Z hw)
  intro n
  change Near (term Z a.1 n hj + term Z b.1 n hj) (term Z c.1 n hj) 0
  by_cases vx : votes x j
  · have ny : ¬ votes y j := fun vy => st.1.2.1 ((st.2.2.1 _ hx _ hy _ dis).mpr
      ⟨(vote _).mp vx,(vote _).mp vy⟩)
    rw [accepted_term Z hw pf a hj vx,rejected_term Z hw b hj ny,
      accepted_term Z hw pf c hj (union.mpr (.inl vx))]
    simp only [Near,add_zero,le_refl,and_self]
  rw [rejected_term Z hw a hj vx,zero_add]
  by_cases vy : votes y j
  · rw [accepted_term Z hw pf b hj vy,accepted_term Z hw pf c hj (union.mpr (.inr vy))]
    simp only [Near,add_zero,le_refl,and_self]
  rw [rejected_term Z hw b hj vy,rejected_term Z hw c hj (fun h => vy ((union.mp h).resolve_left vx))]
  simp only [Near,add_zero,le_refl,and_self]

include hw tr ultra pf alg pan in
theoremₛ cut_additive (ff : fn W B P)
    (law : ∀ x r, ent x r W → CutMean_d pairs r x f H F J w) :
    AdditivePrices Z Z id w B S z W := by
  refine ⟨fun x hx => ?_,?_,?_⟩
  · obtain_dep ⟨r,_,xr⟩ := ff.2.2 _ hx
    exact ⟨r,xr⟩
  · intro x r xr
    obtain_dep ⟨g,a,mr⟩ := law _ _ xr
    exact mean_real Z hw tr a.1 mr
  intro x y v r s t xr ys vt dis join
  obtain_dep ⟨g,a,mr⟩ := law _ _ xr
  obtain_dep ⟨h,b,ms⟩ := law _ _ ys
  obtain_dep ⟨k,c,mt⟩ := law _ _ vt
  exact mean_sum Z a.1 b.1 c.1 (fun _ hj => split_votes Z hw pf alg pan
    (ff.input_mem_of_pairMember xr) (ff.input_mem_of_pairMember ys) dis join a b c hj)
    hw tr ultra mr ms mt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
