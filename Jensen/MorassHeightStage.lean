import MorassCarrierStage

/-! # Uniform preparations at a top label

At an earlier index we need the full carrier tests. At a limit
label we also need the location of the first covering cut.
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

structure TopSpan (Z : M.Models ZF) (ω T A κ β U L B W E s p : M.Domain) : Prop where
  base : Base Z ω κ
  arc : Archive Z ω T A
  sm : SmallLimit_d (pairs Z) ω κ β
  loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s
  std : Standard_d (pairs Z) ω U L B s κ p

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HeightStage_d / heightStageMorass_m (ω A κ β η U X i Y) in M using I :=
  ⟪LayerStage_d(ω,κ,η,X,Y) ∧
    (SmallLimit_d(ω,κ,η) → Primed_d(ω,A,κ,η,U,Y)) ∧
    (η ∈ β → BelowStage_d(ω,A,κ,η,U,X,i,Y))⟫

theoremₛ HeightStage_d.mono (h : HeightStage_d (pairs Z) ω A κ β η U X i Y)
    (arc : Archive Z ω T A) (ij : M.MemberSubset i j) (sub : M.MemberSubset Y P) :
    HeightStage_d (pairs Z) ω A κ β η U X j P :=
  ⟨h.1.mono sub,fun a => (h.2.1 a).mono sub,fun a => (h.2.2 a).mono arc ij sub⟩

namespace TopSpan
variable (top : TopSpan Z ω T A κ β U L B W E s p)
include top

theoremₛ ladder : SeedLadder Z ω κ U B W s p := by
  have g := top.arc.good top.loc.1
  exact ⟨top.base,sparse_at g top.loc.2.2.2.1.1,g.tr,top.std.1⟩

theoremₛ earlier (ab : M.mem α β) (ka : M.mem κ α) :
    ∃ V N D R F t m, FirstSpan_d (pairs Z) ω A κ α V N D R F t ∧
      Standard_d (pairs Z) ω V N D t κ m ∧ M.mem V U := by
  have arc := top.arc
  obtain ⟨_,r,_⟩ := top.sm.smaller arc top.loc.1 top.loc.2.1 ka ab
  obtain ⟨_,_,_,_,_,_,l⟩ := first_span arc.hierarchy r
  obtain ⟨_,d⟩ := l.standard arc.hierarchy (top.sm.2.1.mem ab) ka top.base.lim
  obtain ⟨_,hb,v⟩ := l.below arc top.sm top.loc.1 top.loc.2.1 ka ab
  exact ⟨_,_,_,_,_,_,_,l,d,layer_inside v arc top.loc.1 top.loc.2.1 hb⟩

theoremₛ height_stage (small : Few_d (pairs Z) κ X)
    (hb : η = β ∨ M.mem η β) (kh : M.mem κ η) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y →
      HeightStage_d (pairs Z) ω A κ β η U X i Y := by
  have lad := top.ladder
  have arc := top.arc
  have bo := top.sm.2.1
  have bu := top.loc.2.1
  have base := top.base
  have o : M.IsOrdinal η := hb.elim (fun e => e.symm ▸ bo) bo.mem
  have hu : M.MemberSubset η U :=
    hb.elim (fun e => e.symm ▸ bu) (fun m => sub_comp (bo.transitive _ m) bu)
  obtain ⟨a,ak,h⟩ := lad.layers small o kh hu
  have prime : ∃ b, M.mem b κ ∧ ∀ Y, Hull_d U B s b p p Y →
      SmallLimit_d (pairs Z) ω κ η → Primed_d (pairs Z) ω A κ η U Y := by
    by_cases sm : SmallLimit_d (pairs Z) ω κ η
    · rcases hb with rfl|m
      · obtain ⟨b,bk,g⟩ := lad.primed arc sm top.loc top.std (.inl rfl)
        exact ⟨b,bk,fun _ k _ => g _ k⟩
      obtain ⟨_,_,_,_,_,_,_,l,d,v⟩ := top.earlier m kh
      obtain ⟨b,bk,g⟩ := lad.primed arc sm l d (.inr v)
      exact ⟨b,bk,fun _ k _ => g _ k⟩
    exact ⟨ω,base.wk,fun _ _ r => (sm r).elim⟩
  have low : ∃ c, M.mem c κ ∧ ∀ Y, Hull_d U B s c p p Y →
      M.mem η β → BelowStage_d (pairs Z) ω A κ η U X c Y := by
    by_cases m : M.mem η β
    · obtain ⟨c,ck,g⟩ := lad.below_stage small arc top.loc.1 bo bu m kh
      exact ⟨c,ck,fun _ k _ => g _ k⟩
    exact ⟨ω,base.wk,fun _ _ r => (m r).elim⟩
  obtain ⟨b,bk,f⟩ := prime
  obtain ⟨c,ck,g⟩ := low
  obtain ⟨j,jk,aj,bj⟩ := higher Z base.lim ak bk
  obtain ⟨i,ik,ji,ci⟩ := higher Z base.lim jk ck
  obtain ⟨_,u⟩ := lad.at_seed ak
  obtain ⟨_,v⟩ := lad.at_seed bk
  obtain ⟨_,w⟩ := lad.at_seed ck
  have jo := base.ord.mem jk
  have io := base.ord.mem ik
  have sub := io.transitive _ ji
  have inc := io.transitive _ ci
  exact ⟨i,ik,fun _ y =>
    ⟨(h _ u).mono (u.seed_mono y (sub_comp (jo.transitive _ aj) sub)),
      fun m => (f _ v m).mono (v.seed_mono y (sub_comp (jo.transitive _ bj) sub)),
      fun m => (g _ w m).mono arc inc (w.seed_mono y inc)⟩⟩

end TopSpan

end InfinitaryCombinatorics.Jensen.Morass
