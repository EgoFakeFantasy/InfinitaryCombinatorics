import MorassExistence
import MorassTwoStatement

/-! # A delayed comparison network at κ⁺

At the successor cardinal the bound on the size of **every** smaller
ordinal is κ. Taking this exact cutoff in the Jensen selection leaves
the entire initial segment below κ free of comparison demands.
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

theoremₛ delayed_network (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (all : ∀ x : M.Domain, L_d x) :
    ∃ T A D G, Network Z ω θ μ κ T A D G := by
  obtain ⟨kt,next⟩ := base.next ht
  obtain ⟨C,c,p⟩ := small_layer_club_of_bound next kt base.wk
    (fun x m => (ht.2 x (ht.1.mem m)).mp m) all
  obtain ⟨T,A,u⟩ := top_archive next hu all
  have data : LabelSpace Z ω θ μ κ T A := by
    refine ⟨u,base.wk,kt,?_,small_limit_club next hu all⟩
    intro h hk
    obtain ⟨η,nk,nc,hn⟩ := (Square.club_iff.mpr c).2.1 _ hk
    obtain ⟨b,bk,nb⟩ := next.lim.2.2 _ nk
    refine ⟨b,bk,?_⟩
    intro β r
    rcases ht.1.compare_eq_l Z.1 (r.2.2.1 hk) nk with eq|bn|n
    · exact eq.symm ▸ nb
    · exact (ht.1.mem bk).transitive _ nb _ bn
    exact (r.2.2.2.2 _ n hn (p _ nc)).elim
  obtain ⟨D,sel⟩ := data.select
  have ctx : Selection Z ω θ μ κ T A D := ⟨data,sel⟩
  obtain ⟨G,g⟩ := ctx.table
  exact ⟨T,A,D,G,ctx,g⟩

theoremₛ no_demands (net : Network Z ω θ μ κ T A D G) (kt : M.mem κ θ)
    (zero : ∀ x, ¬ M.mem x e) :
    ∃ B, ComparisonSystem_d θ μ B G ∧ ∀ i, M.mem i κ → Rd_entry_d i e B := by
  obtain ⟨B,read⟩ := net.widths
  refine ⟨B,⟨net.sources read,?_,net.branch θ,net.terminal⟩,?_⟩
  · intro h hk hl
    have br := net.branch h
    have law := net.laws h
    obtain ⟨w,p⟩ := net.width h
    refine ⟨br,law,net.agreement h,w,net.narrow hk p,(read _ hk _).mpr p,?_⟩
    have row : OrdinaryRow_d G h w := by
      refine ⟨p.ord,net.closed h,net.limits h,fun _ m _ => net.cofinal_before p m,?_⟩
      intro y yw co t ty
      obtain ⟨_,b⟩ := p.at_rank yw
      exact net.joint b co ty
    exact row.demand Z hl.1 law br
  intro i ik
  obtain ⟨w,p⟩ := net.width i
  have eq : w = e := by
    apply Z.1.eq_of_same_members
    intro x
    refine iff_of_false ?_ (zero x)
    intro m
    obtain ⟨_,b⟩ := p.at_rank m
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _
      ((net.base.ord.mem kt).transitive _ ik _ (net.raw b.selected).1.1)
  exact eq ▸ (read _ (net.base.ord.transitive _ kt _ ik) _).mpr p

end InfinitaryCombinatorics.Jensen.MorassTwo
