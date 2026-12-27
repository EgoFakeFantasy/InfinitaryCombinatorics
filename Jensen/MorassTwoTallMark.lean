import MorassTwoReferenceRank
import MorassTwoJumpMinimum

/-! # Measuring height using only old columns

For an ordinal z, ask for nonempty sets of columns indexed by z
below the marked column. Every earlier set must be below every later
one. There is no single-valued selection requirement and no induced
horizontal row in the test.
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

set_predicate BelowColumn_d / morassTwoBelowColumn_m (D U p r z) in M :=
  ⟪∃ H, (∀ a ∈ z, ∃ s, rd_entry0_sat_l(a,s,H) ∧ Column_d(D,U,p,s) ∧ ColumnLt_d(s,r)) ∧
    ∀ b ∈ z, ∀ a ∈ b, ∀ s t, rd_entry0_sat_l(a,s,H) → rd_entry0_sat_l(b,t,H) →
      ColumnLt_d(s,t)⟫

set_predicate TallMark_d / morassTwoTallMark_m (D U V κ i u x z) in M :=
  ⟪∃ p r, Ancestors_d(V,κ,x,p) ∧ Column_d(D,U,p,r) ∧ rd_entry0_sat_l(i,u,r) ∧
    BelowColumn_d(D,U,p,r,z)⟫

theoremₛ ColumnRank_d.below_iff (rank : ColumnRank_d D U p T w)
    (pathSeq : Along Z D N U V κ p)
    (rv : Rd_entry_d r v T) (oz : M.IsOrdinal z) :
    BelowColumn_d D U p r z ↔ Le_d z v := by
  let I := pairs Z
  have ov := rank.1.mem (rank.mem rv)
  constructor
  · rintro ⟨H,all,inc⟩
    obtainₛ X, read := ⟪a ∈ z | ∃ b ∈ a, b ∈ v ∧
      ∃ s, rd_entry0_sat_l(a,s,H) ∧ rd_entry0_sat_l(s,b,T)⟫
    refine compare_traces Z oz ov (P := fun a b => ∃ s, Rd_entry_d a s H ∧ Rd_entry_d s b T)
      read ?_ ?_
    · intro a az
      obtain ⟨s,h,c,l⟩ := all _ az
      obtain ⟨b,t⟩ := rank.get c
      exact ⟨b,(rank.lt t rv).mp l,s,h,t⟩
    rintro a b j k ab bz _ _ ⟨s,u,m⟩ ⟨t,l,n⟩
    exact (rank.lt m n).mp (inc b bz a ab s t u l)
  intro le
  obtainₛ B, _range, H, _fn, read := ⟪a ∈ z ↦ s | rd_entry0_sat_l(s,a,T)⟫ using I
  case total =>
    intro a az
    exact rank.from_rank (rank.1.transitive _ (rank.mem rv) _ (le.below ov az))
  case unique =>
    intro a _ s t m n
    rcases pathSeq.column_cmp (rank.col m) (rank.col n) with eq|l|l
    · exact eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((rank.lt m n).mp l)).elim
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((rank.lt n m).mp l)).elim
  refine ⟨H,?_,?_⟩
  · intro a az
    obtain ⟨s,m⟩ := rank.from_rank (rank.1.transitive _ (rank.mem rv) _ (le.below ov az))
    exact ⟨s,(read _ _).mpr ⟨az,m⟩,rank.col m,(rank.lt m rv).mpr (le.below ov az)⟩
  intro b bz a ab s t m n
  exact (rank.lt ((read _ _).mp m).2 ((read _ _).mp n).2).mpr ab

theoremₛ RankedLimit.tall_iff (ctx : RankedLimit Z D N U V κ L θ R)
    (xt : M.mem x θ) (row : AtRow_d R x i u v) (oz : M.IsOrdinal z) :
    TallMark_d D U V κ i u x z ↔ Le_d z v := by
  obtain ⟨_,_,c⟩ := ctx.get_row xt
  obtain ⟨p,ap,t⟩ := ctx.data_at xt c
  obtain ⟨r,a,b⟩ := ctx.read xt c row
  rw [← t.below_iff (ctx.along ap) b oz]
  refine ⟨?_,fun h => ⟨p,r,ap,t.col b,a,h⟩⟩
  rintro ⟨q,s,aq,k,u',h⟩
  obtain rfl := aq.eq ap ctx.top ctx.hl
  exact k.ext Z (t.col b) u' a ▸ h

end InfinitaryCombinatorics.Jensen.MorassTwo
