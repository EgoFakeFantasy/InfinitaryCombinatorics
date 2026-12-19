import MorassTopCrossing

/-! # The common archive through the successor

A top comparison has a small image, and every individual point
is included by all sufficiently late comparisons.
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

structure TopArchive (Z : M.Models ZF) (ω κ θ T A : M.Domain) : Prop where
  base : Base Z ω κ
  ht : M.IsHartogsNumber (pairs Z) θ κ
  arc : Archive Z ω T A
  layer : ∃ N, Layer_d (pairs Z) ω θ T N
  sm : SmallLimit_d (pairs Z) ω κ θ

theoremₛ top_archive (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) : ∃ T A, TopArchive Z ω κ θ T A := by
  have sm := small_successor base ht all
  obtain ⟨T,N,l⟩ := layer_ex Z ht.1 (ht.1.transitive _ (ht.1.transitive _ sm.1 _ base.wk))
  obtain ⟨A,arc⟩ := archive_ex l base.hw
  exact ⟨T,A,base,ht,arc,⟨N,l⟩,sm⟩

theoremₛ TopArchive.top (data : TopArchive Z ω κ θ T A) (bt : M.mem β θ)
    (sm : SmallLimit_d (pairs Z) ω κ β) :
    ∃ U L B W E s p, TopSpan Z ω T A κ β U L B W E s p := by
  obtain ⟨_,a⟩ := data.layer
  obtain ⟨_,_,_,b⟩ := data.arc.row a (.inl rfl)
  obtain ⟨_,ex,_⟩ := data.sm.smaller data.arc b (a.stage data.base.hw).2.2.2.sub sm.1 bt
  obtain ⟨_,_,_,_,_,_,h⟩ := first_span data.arc.hierarchy ex
  obtain ⟨_,d⟩ := h.standard data.arc.hierarchy sm.2.1 sm.1 data.base.lim
  exact ⟨_,_,_,_,_,_,_,data.base,data.arc,sm,h,d⟩

theoremₛ Crossing_d.small_projection (base : Base Z ω κ) (arc : Archive Z ω T A) (x : Crossing_d (pairs Z) ω A h β i X)
    (ik : M.mem i κ) (iso : Mc_iso_d X V j) (tr : OrdinalTrace_d j V β δ)
    (od : M.IsOrdinal δ) : M.mem δ κ := by
  obtain ⟨_,_,_,_,_,_,_,l,p,g⟩ := x.2
  have src := sparse_at (arc.good l.1) l.2.2.2.1.1
  have small := src.small_hull base (few_mem Z ik) p.1.1 p.1.1 g.1
  have v := small.subsize (ZFC.surjection_bound_l (pairs Z) base.choice
    (fn0_function_l (ZF.modelsKP Z) iso.function)
      (fun _ m => (iso.onto _ m).imp fun _ a => ⟨(iso.function.bound_l a).1,a⟩))
  exact (v.sub tr.1).below base.reg.isCardinal od

namespace TopSpan
variable (top : TopSpan Z ω T A κ β U L B W E s p)
include top

theoremₛ small_projection (h : Crossing_d (pairs Z) ω A κ β i X)
    (ik : M.mem i κ) (iso : Mc_iso_d X V j) (tr : OrdinalTrace_d j V β δ)
    (od : M.IsOrdinal δ) : M.mem δ κ :=
  h.small_projection top.base top.arc ik iso tr od

theoremₛ eventually_contains (zu : M.mem z U) :
    ∃ a, M.mem a κ ∧ ∀ i, M.mem i κ → M.mem a i →
      ∀ X, Crossing_d (pairs Z) ω A κ β i X → M.mem z X := by
  obtain ⟨a,ak,Y,g,m⟩ := top.ladder.src.initial_point top.base.lim top.std.1.2 zu
  refine ⟨a,ak,?_⟩
  intro i ik ai X h
  have k := ((crossing_iff top.arc.hierarchy top.loc top.std).mp h).2.1
  exact g.seed_mono k ((top.base.ord.mem ik).transitive _ ai) _ m

end TopSpan

end InfinitaryCombinatorics.Jensen.Morass
