import StrongGuessFrequent
import StrongGuessLabels

/-! # Splitting the square at a regular predecessor

A stationary fibre supplies a row at cofinality κ. Its intersection
with the target club has order type at least κ. Cutting at a proper
accumulation point above the requested rank retains the label and
ensures the smallness needed for successive exclusions.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


theoremₛ regular_reservoir (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (reg : M.IsRegularCardinal (pairs Z) κ) (p : Stable S F H) (m : M.mem i κ)
    (often : ∀ D, Oc_club_d θ D → ∃ z, M.mem z D ∧
      M.IsCofinality (pairs Z) κ z ∧ Rd_entry_d z i H) :
    Reservoir_d (pairs Z) κ θ F H i := by
  intro E e
  obtain ⟨D,d,k⟩ := ctx.acc_club e
  obtain ⟨z,l,cf,h⟩ := often D d
  obtain ⟨C,f⟩ := rows.get _ (p.key h)
  obtainₛ A, a := ⟪x ∈ C | x ∈ E⟫
  have co := high_inter ctx.hw ctx.wk cf ctx.ht.1 (rows.bound f) (rows.club f) e (k z l) a
  have sub : M.MemberSubset A z := fun _ b => (rows.club f).1.1 _ ((a _).mp b).1
  obtain ⟨_,_,q⟩ := or_subset_rank_l (pairs Z) Z (rows.ord f) sub
  obtain ⟨x,n,j⟩ := q.2.1.2 i (cf_le_rank cf sub co q _ m)
  obtain ⟨y,yz,xy,acc⟩ := acc_above ctx.hw ctx.wk cf sub co (sub _ n)
  have old : Oc_acc_d C y := acc_mono (fun _ b => ((a _).mp b).1) acc
  have ys := rows.below f yz old
  obtain ⟨B,g⟩ := rows.get _ ys
  obtain ⟨_,u⟩ := p.get _ ys
  obtain rfl := p.same f yz old h u
  obtainₛ V, v := ⟪w ∈ B | w ∈ E⟫
  have t : Trace A y V := by
    intro w
    have b := rows.trace f yz old g w
    exact (v _).trans ⟨fun ⟨s,r⟩ => ⟨(a _).mpr ⟨(b.mp s).1,r⟩,(b.mp s).2⟩,
      fun ⟨s,r⟩ => ⟨b.mpr ⟨((a _).mp s).1,r⟩,((a _).mp s).2⟩⟩
  have small := rows.small_trace f yz old g
  refine ⟨y,B,V,u,g,small,v,(acc_cut t (fun _ b => b)).mpr acc,
    small.sub (fun _ b => ((v _).mp b).1),.inl ⟨reg,?_⟩⟩
  intro σ s r
  obtain ⟨_,l,b⟩ := r.2.1.1.1.2.2 x ((t _).mpr ⟨n,xy⟩)
  obtain rfl := or_subset_rank_restrict_l (pairs Z) Z (rows.ord g) t q r j b
  exact r.1.transitive _ l

theoremₛ regular_split (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (reg : M.IsRegularCardinal (pairs Z) κ) :
    ∃ G H, Split Z κ θ S G H := by
  obtain ⟨i,W,_,sub,a,frequent⟩ := frequent_rank ctx rows reg
  obtain ⟨R,inj⟩ := ctx.many sub a
  obtainₛ P, one := ⟪{i}⟫
  obtain ⟨J,m⟩ := mark_ranks rows P
  obtain ⟨K,cut,r⟩ := trim_graph rows m.toMarks
  have st := m.single_stable rows one cut
  obtain ⟨H,p,l,read⟩ := marker_labels ctx st (fun e h g => m.single rows one e h g) inj
  have ready (δ) (k : M.mem δ κ) : Reservoir_d (pairs Z) κ θ K H δ := by
    obtain ⟨x,b,v⟩ := inj.1.2.2 δ k
    apply regular_reservoir ctx r reg p k
    intro D d
    obtain ⟨z,n,cf,C,τ,s,f,q,e⟩ := frequent x b D d
    obtain ⟨A,g⟩ := m.get z (rows.key f)
    have xa := (pull_mark Z q (m.pull f g q) e).mpr ((one i).mpr rfl)
    exact ⟨z,n,cf,read _ _ _ _ g xa v⟩
  obtain ⟨G,s⟩ := split_of_reservoirs ctx r p (fun e => l _ _ e)
    (fun δ k => ⟨δ,k,fun _ b => b,ready δ k⟩)
  exact ⟨G,H,s⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
