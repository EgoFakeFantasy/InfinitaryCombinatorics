import MorassTwoColumnOrder
import FineColex

/-! # Ordinal collapse of the vertical order

The surviving data are the ordinal and the graph assigning
a rank to each complete column. Both are unique as actual sets
of the model. The criterion in this file works even at limits
of countable cofinality.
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


set_predicate ColumnRank_d / morassTwoColumnRank_m (D U p T w) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(w) ∧ (∀ t ∈ T, ∃ r x, kpair_sat_l(t,r,x)) ∧
    (∀ r x, rd_entry0_sat_l(r,x,T) → Column_d(D,U,p,r) ∧ x ∈ w) ∧
    (∀ r, Column_d(D,U,p,r) → ∃ x, rd_entry0_sat_l(r,x,T)) ∧
    (∀ x ∈ w, ∃ r, rd_entry0_sat_l(r,x,T)) ∧
    ∀ r s x y, rd_entry0_sat_l(r,x,T) → rd_entry0_sat_l(s,y,T) →
      (ColumnLt_d(r,s) ↔ x ∈ y)⟫

/-- The same internal uniqueness argument applies to columns and to
complete paths. The carrier and order need not themselves be sets here.
Both ranking graphs and their ranges must be sets in the model. -/
structure OrdinalListing (M : Structure.{u}) (carrier : M.Domain → Prop)
    (before : M.Domain → M.Domain → Prop) (T w : M.Domain) : Prop where
  ord : M.IsOrdinal w
  relation : ∀ t, M.mem t T → ∃ r x, KPair_d M t r x
  col : ∀ {r x}, Rd_entry_d r x T → carrier r
  mem : ∀ {r x}, Rd_entry_d r x T → M.mem x w
  get : ∀ {r}, carrier r → ∃ x, Rd_entry_d r x T
  from_rank : ∀ {x}, M.mem x w → ∃ r, Rd_entry_d r x T
  lt : ∀ {r s x y}, Rd_entry_d r x T → Rd_entry_d s y T → (before r s ↔ M.mem x y)

namespace OrdinalListing
variable {carrier : M.Domain → Prop} {before : M.Domain → M.Domain → Prop}
variable (rank : OrdinalListing M carrier before T w)
include rank

theoremₛ same_rank (Z : M.Models ZF) (other : OrdinalListing M carrier before S v)
    (m : Rd_entry_d r x T) (n : Rd_entry_d r y S) : x = y := by
  obtainₛ X, read := ⟪a ∈ w | ∃ s b, rd_entry0_sat_l(s,a,T) ∧
    rd_entry0_sat_l(s,b,S) ∧ ¬ Same_d(a,b)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨a,h,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    (show ∃ a, M.mem a X from ⟨x,(read _).mpr ⟨rank.mem m,r,y,m,n,no⟩⟩)
  obtain ⟨aw,s,b,f,g,bad⟩ := (read _).mp h
  apply bad
  apply Z.1.eq_of_same_members
  intro c
  constructor
  · intro ca
    obtain ⟨t,u⟩ := rank.from_rank (rank.ord.transitive _ aw _ ca)
    obtain ⟨d,l⟩ := other.get (rank.col u)
    have e : c = d := Classical.byContradiction fun ne =>
      least _ ((read _).mpr ⟨rank.mem u,t,d,u,l,ne⟩) ca
    exact e.symm ▸ (other.lt l g).mp ((rank.lt u f).mpr ca)
  intro cb
  obtain ⟨t,u⟩ := other.from_rank (other.ord.transitive _ (other.mem g) _ cb)
  obtain ⟨d,l⟩ := rank.get (other.col u)
  have da := (rank.lt l f).mp ((other.lt u g).mpr cb)
  have e : d = c := Classical.byContradiction fun ne =>
    least _ ((read _).mpr ⟨rank.mem l,t,c,l,u,ne⟩) da
  exact e ▸ da

theoremₛ unique (Z : M.Models ZF) (other : OrdinalListing M carrier before S v) : T = S ∧ w = v := by
  have e r x : Rd_entry_d r x T ↔ Rd_entry_d r x S := by
    constructor
    · intro m
      obtain ⟨_,n⟩ := other.get (rank.col m)
      exact rank.same_rank Z other m n ▸ n
    intro n
    obtain ⟨_,m⟩ := rank.get (other.col n)
    exact rank.same_rank Z other m n ▸ m
  refine ⟨Z.1.eq_of_same_members _ _ fun t =>
    ⟨relation_subset Z rank.relation (fun _ _ => (e _ _).mp) t,
      relation_subset Z other.relation (fun _ _ => (e _ _).mpr) t⟩,?_⟩
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro h
    obtain ⟨_,m⟩ := rank.from_rank h
    exact other.mem ((e _ _).mp m)
  intro h
  obtain ⟨_,m⟩ := other.from_rank h
  exact rank.mem ((e _ _).mpr m)

end OrdinalListing

namespace ColumnRank_d
variable (rank : ColumnRank_d D U p T w)
include rank

theoremₛ col (t : Rd_entry_d r x T) : Column_d D U p r := (rank.2.2.1 _ _ t).1

theoremₛ mem (t : Rd_entry_d r x T) : M.mem x w := (rank.2.2.1 _ _ t).2

theoremₛ get (m : Column_d D U p r) : ∃ x, Rd_entry_d r x T := rank.2.2.2.1 _ m

theoremₛ from_rank (m : M.mem x w) : ∃ r, Rd_entry_d r x T := rank.2.2.2.2.1 _ m

theoremₛ lt (a₀ : Rd_entry_d r x T) (b₀ : Rd_entry_d s y T) :
    ColumnLt_d r s ↔ M.mem x y := rank.2.2.2.2.2 _ _ _ _ a₀ b₀

theoremₛ min (Z : M.Models ZF) : ColumnMin_d D U p := by
  intro X col ne
  obtainₛ Y, cut := ⟪y ∈ w | ∃ r ∈ X, rd_entry0_sat_l(r,y,T)⟫
  have nonempty : ∃ y, M.mem y Y := by
    obtain ⟨_,r⟩ := ne
    obtain ⟨_,t⟩ := rank.get (col _ r)
    exact ⟨_,(cut _).mpr ⟨rank.mem t,_,r,t⟩⟩
  obtain ⟨_,m,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
  obtain ⟨_,r,rx,t⟩ := (cut _).mp m
  refine ⟨r,rx,?_⟩
  intro s sx l
  obtain ⟨_,u⟩ := rank.get (col _ sx)
  exact least _ ((cut _).mpr ⟨rank.mem u,s,sx,u⟩) ((rank.lt u t).mp l)

theoremₛ listing : OrdinalListing M (Column_d D U p) ColumnLt_d T w :=
  ⟨rank.1,rank.2.1,rank.col,rank.mem,rank.get,rank.from_rank,rank.lt⟩

theoremₛ same_rank (Z : M.Models ZF) (other : ColumnRank_d D U p S v)
    (m : Rd_entry_d r x T) (n : Rd_entry_d r y S) : x = y :=
  rank.listing.same_rank Z other.listing m n

theoremₛ unique (Z : M.Models ZF) (other : ColumnRank_d D U p S v) : T = S ∧ w = v :=
  rank.listing.unique Z other.listing

end ColumnRank_d

theoremₛ Along.enumerate (ctx : Along Z D N U V H p) (least : ColumnMin_d D U p) :
    ∃ T w, ColumnRank_d D U p T w := by
  let I := pairs Z
  obtain ⟨X,cols⟩ := ctx.column_set
  obtainₛ R, _rel, read := ⟪r, s ∈ X | ColumnLt_d(r,s)⟫ using I
  have o : Fine.Order R X := by
    constructor
    · intro _ m a
      exact ctx.column_irr ((cols _).mp m) ((read _ _).mp a).2.2
    · intro r s t mr ms mt a b
      exact (read _ _).mpr ⟨mr,mt,ctx.column_trans ((cols _).mp mr) ((cols _).mp ms)
        ((cols _).mp mt) ((read _ _).mp a).2.2 ((read _ _).mp b).2.2⟩
    · intro r s mr ms
      rcases ctx.column_cmp ((cols _).mp mr) ((cols _).mp ms) with eq|l|l
      · exact .inl eq
      · exact .inr (.inl ((read _ _).mpr ⟨mr,ms,l⟩))
      exact .inr (.inr ((read _ _).mpr ⟨ms,mr,l⟩))
    intro A sub ne
    obtain ⟨r,ra,h⟩ := least _ (fun _ m => (cols _).mp (sub _ m)) ne
    refine ⟨r,ra,?_⟩
    intro s sa
    rcases ctx.column_cmp ((cols _).mp (sub _ ra)) ((cols _).mp (sub _ sa)) with eq|l|l
    · exact .inl eq
    · exact .inr ((read _ _).mpr ⟨sub _ ra,sub _ sa,l⟩)
    exact (h _ sa l).elim
  obtain ⟨w,T,ow,b,ord⟩ := o.rank Z
  have f := b.1.1
  refine ⟨T,w,ow,f.1.1,?_,?_,?_,?_⟩
  · exact fun _ _ e => ⟨(cols _).mp (f.input_mem_of_pairMember e),f.output_mem_of_pairMember e⟩
  · intro r col
    obtain ⟨_,_,m⟩ := f.2.2 _ ((cols _).mpr col)
    exact ⟨_,m⟩
  · intro x xw
    obtain ⟨_,_,m⟩ := b.2 _ xw
    exact ⟨_,m⟩
  intro r s x y m n
  exact (and_iff_right (f.input_mem_of_pairMember n)).symm.trans
    ((and_iff_right (f.input_mem_of_pairMember m)).symm.trans
      ((read _ _).symm.trans (ord _ _ _ _ m n)))

end InfinitaryCombinatorics.Jensen.MorassTwo
