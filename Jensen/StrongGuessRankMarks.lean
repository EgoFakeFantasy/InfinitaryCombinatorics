import StrongGuessSplit

/-! # Marking a fixed internal set of ranks

The rank map is the canonical rank of the underlying row.
The same set of ranks is used throughout. It need not be closed
or even unbounded.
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


structure RankMarks (Z : M.Models ZF) (S F P H : M.Domain) : Prop extends Marks S F H where
  pull : ∀ {z C A τ r}, Rd_entry_d z C F → Rd_entry_d z A H →
    Or_subset_rank_d (pairs Z) C τ r → Pull_d C r P A

theoremₛ mark_ranks (rows : Rows Z κ θ S F) (P : M.Domain) :
    ∃ H, RankMarks Z S F P H := by
  let I := pairs Z
  obtainₛ U, pow := ⟪𝒫(θ)⟫
  obtainₛ (point) H, fn, read := ⟪z ∈ S ↦ A ∈ U | ∃ C τ r,
    rd_entry0_sat_l(z,C,F) ∧ Or_subset_rank_d(C,τ,r) ∧ Pull_d(C,r,P,A)⟫ using I
  case value =>
    intro z m
    obtain ⟨C,f⟩ := rows.get _ m
    obtain ⟨τ,r,_,q⟩ := rows.rank f
    obtain ⟨A,a⟩ := pull_exists Z C r P
    have s : M.MemberSubset A θ := fun x k =>
      rows.height.transitive _ (rows.bound f) _ ((rows.club f).1.1 _ ((a x).mp k).1)
    refine ⟨A,(pow _).mpr s,⟨C,τ,r,f,q,a⟩,?_⟩
    rintro B ⟨D,σ,t,g,h,b⟩
    obtain rfl := rows.unique f g
    obtain ⟨rfl,rfl⟩ := rank_unique Z (rows.ord f) (rows.club f).1.1 q h
    exact Z.1.eq_of_same_members _ _ fun x => (a x).trans (b x).symm
  have pull {z C A τ r} (f : Rd_entry_d z C F) (e : Rd_entry_d z A H)
      (q : Or_subset_rank_d I C τ r) : Pull_d C r P A := by
    obtain ⟨D,σ,t,g,h,b⟩ := ((read z A).mp e).2
    obtain rfl := rows.unique f g
    obtain ⟨rfl,rfl⟩ := rank_unique Z (rows.ord f) (rows.club f).1.1 q h
    exact b
  have tbl := table_of_function Z fn
  refine ⟨H,⟨tbl,?_,?_⟩,pull⟩
  · intro z C A f e
    obtain ⟨_,_,_,q⟩ := rows.rank f
    exact fun x m => ((pull f e q x).mp m).1
  intro z C y A B f m a e g
  obtain ⟨D,d⟩ := rows.get _ (tbl.key g)
  obtain ⟨_,_,_,q⟩ := rows.rank f
  obtain ⟨_,_,_,r⟩ := rows.rank d
  have b := pull d g r
  have u := pull f e q
  have cut := rows.trace f m a d
  intro x
  constructor
  · intro k
    obtain ⟨xd,j,l,p⟩ := (b x).mp k
    obtain ⟨xc,xy⟩ := (cut _).mp xd
    obtain ⟨_,_,v⟩ := q.2.1.1.1.2.2 _ xc
    obtain rfl := or_subset_rank_restrict_l I Z (rows.ord d) cut q r v p
    exact ⟨(pull_mark Z q u v).mpr l,xy⟩
  rintro ⟨k,xy⟩
  obtain ⟨xc,j,l,p⟩ := (u x).mp k
  obtain ⟨_,_,v⟩ := r.2.1.1.1.2.2 _ ((cut _).mpr ⟨xc,xy⟩)
  obtain rfl := or_subset_rank_restrict_l I Z (rows.ord d) cut q r p v
  exact (pull_mark Z r b v).mpr l

theoremₛ pull_size (rank : Or_subset_rank_d (pairs Z) C τ r) (pull : Pull_d C r P A) :
    M.CardinalLessOrEqual (pairs Z) A P := by
  let I := pairs Z
  obtainₛ (point) G, fn, read := ⟪x ∈ A ↦ i ∈ P | rd_entry0_sat_l(x,i,r)⟫ using I
  case value =>
    intro x m
    obtain ⟨_,i,k,e⟩ := (pull x).mp m
    exact ⟨i,k,e,fun _ d => rank.2.1.1.1.1.2 _ _ _ e d⟩
  exact ⟨G,fn,fun x y i a b =>
    rank.2.1.1.2 _ _ _ ((read x i).mp a).2 ((read y i).mp b).2⟩

theoremₛ pull_unbounded (l : M.IsLimitOrdinal z) (c : Oc_club_d z C)
    (rank : Or_subset_rank_d (pairs Z) C κ r) (pull : Pull_d C r P A)
    (co : Oc_acc_d P κ) : Oc_acc_d A z := by
  have step (x) (m : M.mem x z) : ∃ y, M.mem y z ∧ M.mem x y ∧ M.mem y A := by
    obtain ⟨u,n,k⟩ := c.2 _ m
    obtain ⟨_,b,e⟩ := rank.2.1.1.1.2.2 u n
    obtain ⟨j,jk,t,p⟩ := co.2 _ b
    obtain ⟨y,yc,g⟩ := rank.2.1.2 j jk
    have yz := c.1.1 _ yc
    exact ⟨y,yz,(l.1.mem yz).transitive _ ((rank_lt_iff Z rank g e).mpr t) _ k,
      (pull_mark Z rank pull g).mpr p⟩
  obtain ⟨_,m⟩ := l.2.1
  exact ⟨(step _ m).imp fun _ h => ⟨h.1,h.2.2⟩,step⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
