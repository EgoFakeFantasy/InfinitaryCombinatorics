import MorassTwoSpanArrows

/-! # All left branches follow from the upper row laws

No normalization of the first upper width, cardinal comparison,
extra family of inclusions or external well-foundedness is needed.
The first putative failure is ruled out using successor composition
or the rigidity argument at a limit.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate SpansAt_d / morassTwoSpansAt_m (D U j) in M :=
  ⟪∀ i ∈ j, ∀ a A b B, Cell_d(U,i,a,A) → Cell_d(U,j,b,B) → Lefts_d(D,U,i,j,a,b)⟫

set_predicate OldLevels_d / morassTwoOldLevels_m (D U H) in M :=
  ⟪∀ j ∈ H, ∀ i ∈ j, ∀ a A f x y, Cell_d(U,i,a,A) → Leg_d(U,i,j,f) →
    x ∈ a → y ∈ a → Level_d(f,x,y) → Same_d(x,y) ∧ FixesThrough_d(D,y,f)⟫

theoremₛ Stages_d.spans_at (s : Stages_d D U H) (low : Stage Z D N) (oh : M.IsOrdinal H)
    (bound : NarrowLevels_d U H N) (kh : M.mem k H) (prev : Spans_d D U k) : SpansAt_d D U k := by
  intro i ik a A c C ci ck
  rcases limit_or_next Z (oh.mem kh) ik with lim|⟨j,z⟩
  · have ctx : SpanLimit Z D N U H k c C := ⟨⟨s,oh,kh,lim,ck⟩,low,bound,prev⟩
    exact ctx.lefts ik ci
  have jk := z.predecessor_mem
  have jh := oh.transitive _ kh _ jk
  obtain ⟨b,B,cj⟩ := s.1.cell jh
  have row := s.row kh ck
  obtain ⟨all,_,_,g,r,_⟩ := row.step z cj
  have last : Lefts_d D U j k b c := ⟨r.grows (row.map cj g),all⟩
  rcases pred_cases Z z ik with rfl|ij
  · obtain ⟨rfl,_⟩ := s.1.eq jh ci cj
    exact last
  exact (prev _ jk _ ij _ _ _ _ ci cj).compose last low (bound _ kh _ _ ck)
    (s.row jh cj) ci (row.triple ij jk ci)

theoremₛ Stages_d.spans (s : Stages_d D U H) (low : Stage Z D N) (oh : M.IsOrdinal H)
    (bound : NarrowLevels_d U H N) : Spans_d D U H := by
  obtainₛ X, read := ⟪k ∈ H | ¬ SpansAt_d(D,U,k)⟫
  intro j jh
  change SpansAt_d D U j
  apply Classical.byContradiction
  intro n
  obtain ⟨k,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨j,(read _).mpr ⟨jh,n⟩⟩
  obtain ⟨kh,bad⟩ := (read _).mp m
  apply bad
  apply s.spans_at low oh bound kh
  intro i ik
  change SpansAt_d D U i
  exact Classical.byContradiction fun p => min _ ((read _).mpr ⟨oh.transitive _ kh _ ik,p⟩) ik

theoremₛ Stages_d.old_levels (s : Stages_d D U H) (low : Stage Z D N)
    (oh : M.IsOrdinal H) (bound : NarrowLevels_d U H N) : OldLevels_d D U H := by
  have sp := s.spans low oh bound
  intro j jh i ij a A f x y ci l xa ya xy
  obtain ⟨_,_,cj⟩ := s.1.cell jh
  exact (sp _ jh _ ij _ _ _ _ ci cj).old low (bound _ jh _ _ cj)
    s oh jh ci cj l xa ya xy

set_predicate SpansLaw_d / morassTwoSpansLaw_m () in M :=
  ⟪∀ D N U H, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(D,N) →
    Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) → NarrowLevels_d(U,H,N) →
    Spans_d(D,U,H) ∧ OldLevels_d(D,U,H)⟫

def spansLaw : Sentence := ⟨morassTwoSpansLaw_m,morassTwoSpansLaw_m_freeClosed⟩

theoremₛ spansLaw_models (Z : M.Models ZF) : M.SatisfiesSentence spansLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoSpansLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U H o d h s b
  have low : Stage Z D N := ⟨o,d⟩
  exact ⟨s.spans low h b,s.old_levels low h b⟩

theoremₛ spansLaw_derives : Derives ZF spansLaw :=
  of_models .extensionality fun _ => spansLaw_models

theoremₛ spansLaw_in_L_derives : Derives ZF (inL spansLaw) :=
  in_L _ fun _ h => spansLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
