import Formalizations.UniversalNull.FiniteState
import Formalizations.UniversalNull.SampleExtension

/-! Preservation of the *same* grid codes across a dense embedding.
The input includes the ultrafilter realizing the old probability. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {o d e N O : M.Domain}
open CantorMass

theoremₛ same_limit (hw : M.IsOmega w) (trials : Trials_d pairs w J I L)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (first : Limit_d pairs w H F x r) (second : Limit_d pairs w H G y s)
    (keep : ∀ j, M.mem j J → (Vote_d M F x j ↔ Vote_d M G y j)) : r = s := by
  have same n k l (nk : ent n k r) (nl : ent n l s) : k = l := by
    obtain_dep ⟨U,hu,a⟩ := first.2 n k nk
    obtain_dep ⟨V,hv,b⟩ := second.2 n l nl
    obtain_dep ⟨D,hd,du,dv⟩ := common_trial ultra hu hv
    obtain_dep ⟨X,cx,c⟩ := a D du
    obtain_dep ⟨Y,cy,d⟩ := b D dv
    have eq := Z.1.eq_of_same_members X Y fun j =>
      (cx j).trans ((and_congr_right fun hj => keep j ((trials.1 D hd).1 j hj)).trans (cy j).symm)
    subst Y
    rcases c.2.2 l d.1 d.2.1 with lk | lk
    · rcases d.2.2 k c.1 c.2.1 with kl | kl
      · exact (KP.mem_irrefl_d kp k (((hw.isOrdinal kp).mem
          (first.1.output_mem_of_pairMember nk)).transitive l lk k kl)).elim
      exact kl
    exact lk.symm
  apply Z.1.eq_of_same_members
  intro v
  constructor
  · intro vr
    obtain_dep ⟨n,k,pair⟩ := first.1.1.1 v vr
    have nk : ent n k r := ⟨v,pair,vr⟩
    obtain_dep ⟨l,_,nl⟩ := second.1.2.2 n (first.1.input_mem_of_pairMember nk)
    obtain_dep ⟨u,p,us⟩ := nl
    exact ((pairs).unique p ((same n k l nk ⟨u,p,us⟩) ▸ pair)) ▸ us
  intro vs
  obtain_dep ⟨n,l,pair⟩ := second.1.1.1 v vs
  have nl : ent n l s := ⟨v,pair,vs⟩
  obtain_dep ⟨k,_,nk⟩ := first.1.2.2 n (second.1.input_mem_of_pairMember nl)
  obtain_dep ⟨u,p,ur⟩ := nk
  exact ((pairs).unique p ((same n k l ⟨u,p,ur⟩ nl).symm ▸ pair)) ▸ ur

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate DenseExtension_d / denseExtension_m () bound in M using K₀ :=
  ⟪∀ w A R z B S t h J I L F H f, Formula.satisfies_isOmega_iff(w) →
    algebra_sat_l(A,R,z) → algebra_sat_l(B,S,t) → inclusion_sat_l(A,R,z,B,S,t,h) →
    (∀ b ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(b,t) →
      ∃ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) ∧
        ∃ a, entry_sat_l(x,a,h) ∧ entry_sat_l(a,b,S)) →
    panel_sat_l(A,R,z,J,F) → trials_sat_l(w,J,I,L) → Samples.positive_sat_l(w,A,z,L,F) →
    FilterZF.maximal_sat_d(I,H) → L ⊆ H → probability_sat_l(w,A,R,z,f) →
    (∀ x r, entry_sat_l(x,r,f) → limit_sat_l(w,H,F,x,r)) →
    ∃ G g, panel_sat_l(B,S,t,J,G) ∧ Samples.positive_sat_l(w,B,t,L,G) ∧
      probability_sat_l(w,B,S,t,g) ∧ (∀ y r, entry_sat_l(y,r,g) → limit_sat_l(w,H,G,y,r)) ∧
      ∀ x y, entry_sat_l(x,y,h) → ∀ r, entry_sat_l(x,r,f) ↔ entry_sat_l(y,r,g)⟫
end

theoremₛ dense_extension_in_model : DenseExtension_d pairs := by
  intro w A R z B S t h J I L F H f hw alg big inc dense panel trials pos ultra sub prob old
  obtain_dep ⟨G,pg,keep,law⟩ := extension_in_model Z w A R z B S t h J F hw alg big inc panel
  have positive := ((law I L trials).2 dense pos).1
  obtain_dep ⟨P,g,space,gn,lim⟩ := limits_exist Z hw ultra B G
  refine ⟨G,g,pg,positive,from_limits Z hw big pg trials positive ultra sub space gn lim,lim,?_⟩
  obtain_dep ⟨_,_,fn⟩ := prob.1
  intro x y xy r
  constructor
  · intro xr
    obtain_dep ⟨s,_,ys⟩ := gn.2.2 y (inc.1.1.output_mem_of_pairMember xy)
    exact (same_limit Z hw trials ultra (old x r xr) (lim y s ys) (keep x y xy)).symm ▸ ys
  intro yr
  obtain_dep ⟨s,_,xs⟩ := fn.2.2 x (inc.1.1.input_mem_of_pairMember xy)
  exact (same_limit Z hw trials ultra (old x s xs) (lim y r yr) (keep x y xy)) ▸ xs

def denseExtension : Sentence := ⟨denseExtension_m,denseExtension_m_freeClosed⟩

theoremₛ derives_denseExtension : Derives ZFC denseExtension := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (denseExtension_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (dense_extension_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
