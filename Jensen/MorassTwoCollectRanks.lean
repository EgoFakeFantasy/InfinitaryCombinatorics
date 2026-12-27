import MorassTwoReachable

/-! # From separate path ranks to one large atlas

For the forward direction use regularity of μ and at most θ incidence
codes. The μ many positions with a single code are positions in a single
well-order. For the converse no bound on 2^κ is used.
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

theoremₛ Tags.collect_ranks (idx : Tags Z κ J r s t) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (each : ∀ β, M.mem β B → ReachAtCode_d (pairs Z) κ θ J r s t C β)
    (large : ¬ M.CardinalLessOrEqual (pairs Z) B θ) :
    ∃ P, Simultaneous_d (pairs Z) κ θ P := by
  obtain ⟨_,m⟩ := large_nonempty Z large
  obtain ⟨D,U,V,L,R,E,A,p,src,h,⟨P,T,w,book,_⟩,inc⟩ := each _ m
  have ctx := (openProjection_iff Z).mp src
  have sub : M.MemberSubset B w := by
    intro β mb
    obtain ⟨_,b⟩ := (each _ mb).read base ht idx ctx inc h
    exact book.contains Z b
  refine ⟨P,D,U,V,L,R,E,A,src,h,ctx.atlas_for_paths base h
    (fun _ n => (book.1 _).mp n) ?_⟩
  intro small
  have le := ZFC.surjection_bound_l (pairs Z) base.choice
    (fn0_function_l (ZF.modelsKP Z) book.2.2.1) book.2.2.2.1
  exact large (smaller Z (ZF.exists_inclusionInjection Z (pairs Z) sub) (smaller Z le small))

theoremₛ UnboundedRanks_d.collect (h : UnboundedRanks_d (pairs Z) κ θ μ)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (small : SmallPower_d (pairs Z) κ θ) :
    ∃ P, Simultaneous_d (pairs Z) κ θ P := by
  obtain ⟨P,ps,bound⟩ := small
  obtain ⟨J,r,s,t,idx⟩ := tags base
  let ρ : Env M 6 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push θ |>.push J
    |>.push r |>.push s |>.push t
  let φ : BinarySchema 6 := {code :=
    closedₛ morassTwoReachAtCode_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read C β : φ.denote ρ C β ↔ ReachAtCode_d (pairs Z) κ θ J r s t C β :=
    readₛ morassTwoReachAtCode_sat_l (pairs Z) Z.1 ..
  have large : ¬ M.CardinalLessOrEqual (pairs Z) μ θ :=
    fun m => KP.mem_irrefl_d (ZF.modelsKP Z) _ ((hu.2 _ hu.1).mpr m)
  obtain ⟨C,_,B,big,fibre⟩ := large_fibre (base.next ht).2 hu bound large φ ρ read
    (fun β m => ((unbounded_iff Z).mp h β m).code ps J r s t)
  exact idx.collect_ranks base ht (fun _ m => (fibre _ m).2) big

theoremₛ Simultaneous_d.ranks (h : Simultaneous_d (pairs Z) κ θ Q)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) : UnboundedRanks_d (pairs Z) κ θ μ := by
  obtain ⟨D,U,V,L,R,E,A,src,g,big⟩ := h
  obtain ⟨_,m⟩ := large_nonempty Z big.2.2.2.2.2
  obtain ⟨P,T,w,b⟩ := path_book (base.next ht).2 (big.build base ht).1 (big.2.2.2.2.1 _ m)
  have sub : M.MemberSubset Q P := fun _ n => (b.1 _).mpr (big.2.2.2.2.1 _ n)
  have inj : M.CardinalLessOrEqual (pairs Z) P w :=
    ⟨T,fn0_function_l (ZF.modelsKP Z) b.2.2.1,b.2.2.2.2.1⟩
  have incl : M.MemberSubset μ w := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hu.1 b.2.1 with eq|le|lt
    · subst w
      exact fun _ m => m
    · exact b.2.1.transitive _ le
    exact (big.2.2.2.2.2 (smaller Z (ZF.exists_inclusionInjection Z (pairs Z) sub)
      (smaller Z inj ((hu.2 _ b.2.1).mp lt)))).elim
  apply (unbounded_iff Z).mpr
  intro β n
  obtain ⟨p,u⟩ := b.position (incl _ n)
  exact ⟨D,U,V,L,R,E,A,p,src,g,u⟩

theoremₛ ranks_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (small : SmallPower_d (pairs Z) κ θ) :
    UnboundedRanks_d (pairs Z) κ θ μ ↔ ∃ P, Simultaneous_d (pairs Z) κ θ P :=
  ⟨fun h => h.collect base ht hu small,fun ⟨_,h⟩ => h.ranks base ht hu⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
