import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Copies

/-! # Extending the list of allowed operations

One graph packages the current operations. A guard tracks its whole
operation on a collapse. For a new graph only restrictions to closed
subsets of the image need to commute. Adjoinability is a first-order
predicate so the induction applies even to nonstandard finite programs.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}

section
variable (k : M.Models KP)

set_predicate Stronger / stronger_m (X R G) in M using k,k.1 :=
  ⟪∀ U, Ra_tclosed_d(X,R,U) → Ra_tclosed_d(X,G,U)⟫

set_predicate Drawing / drawing_m (P μ s U N W j) in M using k.1 :=
  ⟪s ⊆ U ∧ μ ∈ U ∧ (∃ D, Oc_club_d(μ,D) ∧ D ⊆ U) ∧
    Formula.satisfies_isTransitive_iff(N) ∧ ja_step_sat_l(P,N,W) ∧ InverseCopy(U,N,j)⟫

set_predicate Tracks / tracks_m (P μ s X R F) in M using k,k.1 :=
  ⟪∀ U N W j, Ra_tclosed_d(X,R,U) → Drawing(P,μ,s,U,N,W,j) →
    ∃ f ∈ W, Fn0_d(N,N,f) ∧ Ra_comm_d(j,f,F)⟫

set_predicate Guard / guard_m (P μ s X Y G β R) in M using k,k.1 :=
  ⟪R ∈ Y ∧ Fn0_d(X,X,R) ∧ Stronger(X,R,G) ∧ Tracks(P,μ,s,X,R,R) ∧ ¬ PlainFill(X,R,s,β)⟫

set_predicate Adjoinable / adjoinable_m (P μ s X Y G β F) in M using k,k.1 :=
  ⟪∀ R, Guard(P,μ,s,X,Y,G,β,R) →
    ∃ S, Guard(P,μ,s,X,Y,G,β,S) ∧ Stronger(X,S,R) ∧ Stronger(X,S,F) ∧ Tracks(P,μ,s,X,S,F)⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

def OnClosed (P μ s X R F : M.Domain) : Prop :=
  ∀ U N W j, Ra_tclosed_d X R U → Drawing (M := M) P μ s U N W j →
    ∃ f, M.mem f W ∧ Fn0_d N N f ∧ ∀ V, M.MemberSubset V U →
      Ra_tclosed_d X F V → Ra_link_d j V f F

theoremₛ Stronger.trans (a : Stronger (M := M) X S R) (b : Stronger (M := M) X R G) :
    Stronger (M := M) X S G := fun U h => b U (a U h)

theoremₛ Tracks.weaken (a : Tracks (M := M) P μ s X R F) (b : Stronger (M := M) X S R) :
    Tracks (M := M) P μ s X S F := fun U N W j h => a U N W j (b U h)

theoremₛ Tracks.onClosed (a : Tracks (M := M) P μ s X R F) : OnClosed (M := M) P μ s X R F := by
  intro U N W j cl src
  haveₛ⟨f,fw,fn,comm⟩ := a U N W j cl src
  exact ⟨f,fw,fn,fun _ _ _ => comm.link_l⟩

theoremₛ OnClosed.upgrade (a : OnClosed (M := M) P μ s X R F)
    (b : Stronger (M := M) X S R) (c : Stronger (M := M) X S F) :
    Tracks (M := M) P μ s X S F := by
  intro U N W j cl src
  haveₛ⟨f,fw,fn,h⟩ := a U N W j (b U cl) src
  exact ⟨f,fw,fn,(h U (fun _ h => h) (c U cl)).full_l
    (fun _ _ xy => (src.2.2.2.2.2.1.bound_l xy).2)⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
