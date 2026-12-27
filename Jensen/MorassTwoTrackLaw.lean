import MorassTwoTrackStart

/-! # Finishing an arbitrary internal set of gaps

Internal dependent choice applies until a solution has been reached.
The only interface left to the upper construction is the proper-limit
completion. Neither the request nor its order type is required to be finite.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

theoremₛ finish_of_limits (base : Base Z ω κ) (top : TowerAt_d (pairs Z) κ D U j)
    (start : Outstanding_d i X j D U a s)
    (close : ∀ P H E T θ, TrackLimit Z κ D U j a i X s P H E T θ →
      ∃ F V c v, TrackExtension Z κ j i X P H F V c v) :
    FinishTrack_d (pairs Z) κ D U j a i X s := by
  apply Classical.byContradiction
  intro miss
  have step (H P : M.Domain) (hk : M.mem H κ) (ctx : EntranceRun Z κ D U j a i X s P H) :
      ∃ F V c v, TrackRule_d (pairs Z) κ D U j a i X s P H F V c v := by
    by_cases hj : Le_d H j
    · exact ⟨_,_,_,_,ctx.initial base top start hj⟩
    have jh := Le_d.lt_of_not_rev Z top.ord (base.ord.mem hk) hj
    suffices ∃ F V c v, TrackExtension Z κ j i X P H F V c v by
      obtain ⟨_,_,_,_,h⟩ := this
      exact ⟨_,_,_,_,h.continue_run ctx base jh miss⟩
    rcases limit_or_next Z (base.ord.mem hk) jh with lim|⟨_,suc⟩
    · obtain ⟨_,_,_,h⟩ := ctx.gather base hk lim jh
      exact close _ _ _ _ _ h
    exact ctx.successor base jh suc
  obtain ⟨_,ctx⟩ := track_choice base step
  exact ctx.impossible base (top.small base.ord)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate AllEntrancesLaw_d / morassTwoAllEntrancesLaw_m () in M using I :=
  ⟪∀ ω κ D N U H j a, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Tower_d(κ,D,N,U,H,j,a) → Rooted_d(U,H) →
    (∀ i X s, Outstanding_d(i,X,j,D,U,a,s) → FinishTrack_d(κ,D,U,j,a,i,X,s)) ∧
    ∀ i X, i ∈ a → EntranceLabels_d(D,i,X) →
    ∃ F K W R k l b c t n, CutWitness_d(κ,D,U,j,a,i,X,F,K,W,R,k,l,b,c,t,n) ∧
      ∀ P, ∃ G T, TowerExtension_d(κ,P,F,W,l,G,T)⟫

def allEntrances : Sentence := ⟨morassTwoAllEntrancesLaw_m,morassTwoAllEntrancesLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
