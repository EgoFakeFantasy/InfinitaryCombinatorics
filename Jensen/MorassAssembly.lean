import MorassUnionHistory
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # From the partial comparison table to a single simplified morass

Transfinite dependent choice in the object model chooses an entire
legal next state. At a limit we gather the previous records and run
the simultaneous step. At κ the same diagonal feeds the terminal
chain theorem directly.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ History.advance (hist : History Z κ G B R h)
    (base : Base Z ω κ) (sys : ComparisonSystem_d κ θ B G) (hk : M.mem h κ) :
    ∃ n E T, Depth_d h n ∧ Built_d κ G B E T n ∧ Continues_d R h E T := by
  obtain ⟨n,depth⟩ := depth_ex Z hist.seq.1
  by_cases ne : ∃ i, M.mem i h
  · obtain ⟨i,ih⟩ := ne
    rcases limit_or_next Z hist.seq.1 ih with lim|⟨_,s⟩
    · obtain ⟨D,S,b,past⟩ := hist.at_limit lim
      obtain ⟨E,T,step,old⟩ := b.at_limit base sys lim hk depth
      exact ⟨n,E,T,depth,step,fun _ jh _ _ _ c d =>
        (past _ jh _ _ _ c d).comp old (lim.1.transitive _ (d.below Z lim jh))⟩
    exact hist.next base s
  obtain ⟨D,S,b⟩ := base.initial (fun _ ih => ne ⟨_,ih⟩) G B depth
  exact ⟨n,D,S,depth,b,fun _ ih => (ne ⟨_,ih⟩).elim⟩

theoremₛ ComparisonSystem_d.build (sys : ComparisonSystem_d κ θ B G) (base : Base Z ω κ) :
    ∃ D S, Built_d κ G B D S κ := by
  let I := pairs Z
  let φ : BinarySchema 3 := {code :=
    closedₛ buildStepMorass_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 3 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push G |>.push B
  have read R z : φ.denote ρ R z ↔ BuildStep_d I κ G B R z :=
    readₛ buildStepMorass_sat_l I Z.1 ..
  obtain ⟨R,run⟩ := ZFC.transfinite_dependent_choice_l I base.choice base.hw base.ord φ ρ (by
    intro h F hk seq
    obtain ⟨n,E,T,depth,step,past⟩ := (read_history Z read seq).advance base sys hk
    obtain ⟨z,p⟩ := I.total E T
    exact ⟨z,(read F z).mpr ⟨h,E,T,n,seq.1.2.2,p,depth,step,past⟩⟩)
  obtain ⟨D,S,b,_⟩ := (read_history Z read run).at_limit base.lim
  exact ⟨D,S,b⟩

theoremₛ ComparisonSystem_d.complete (sys : ComparisonSystem_d κ θ B G)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    Exists_d (pairs Z) κ θ := by
  obtain ⟨D,S,b⟩ := sys.build base
  exact b.complete base ht sys

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Assembly_d / comparisonAssembly_m () in M using I :=
  ⟪∀ ω κ θ B G, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ComparisonSystem_d(κ,θ,B,G) → Exists_d(κ,θ)⟫

def assembly : Sentence := ⟨comparisonAssembly_m,comparisonAssembly_m_freeClosed⟩

theoremₛ assembly_models (H : M.Models ZFC) : M.SatisfiesSentence assembly := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (comparisonAssembly_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ B G hw wk reg ht sys
  exact sys.complete ⟨H,hw,wk,reg⟩ ht

theoremₛ assembly_derives : Derives ZFC assembly :=
  of_models (.zf .extensionality) fun _ => assembly_models

theoremₛ assembly_in_L_derives : Derives ZF (inL assembly) :=
  in_L _ fun _ h => assembly_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
